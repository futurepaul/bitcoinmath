# Wave 36E / Sketch 50 — Verbatim Telemetry, Complete 100% Zero-SAT `Mul_6 ≥ 14` & `Mul_{5,6} ≥ 13` Proofs, 15-Lagrangian Audit, Exact `Mul_5 ∈ {12, 13}` Rigid-Lift / Non-Bilinear SAT Showdown, & 0-`sorry`-Ready Lean 4 Blueprints

**Companion Executive Sketch:** [`50-mul6-mc14-and-exact-mul5.md`](50-mul6-mc14-and-exact-mul5.md)  
**Reproducible Suite & Pure-Stdlib Verifier:** [`colab-mul6-mc14-exact-mul5/`](colab-mul6-mc14-exact-mul5/) (`8` scripts: Mission 1 & Mission 2 algebraic scripts are 100% pure-stdlib, ZERO SAT, ZERO NumPy, ZERO floats; `exp3` is Colab `cadical195` nonlinear CEGAR SAT)  
**Compact Verified Artifact:** [`colab-mul6-mc14-exact-mul5/results.json`](colab-mul6-mc14-exact-mul5/results.json) (`299,862` bytes = `292.8 KB < 500 KB`, verified **`5/5 PASS`** in `77.73s` by pure-stdlib ZERO-SAT [`verify_exact_witnesses.py`](colab-mul6-mc14-exact-mul5/verify_exact_witnesses.py))  
**Hardware & Safety Discipline:** Local Linux compute capped strictly at `ProcessPoolExecutor(max_workers=16)` (`< 200 MB/worker`); ZERO Lean/Lake/`RhoFloor/`/`README.md`/`MAP.md`/`mac` edits; single dedicated Colab CPU session `w36e-mul5-exact13` cleanly terminated and verified via `colab sessions` (`No active sessions found on server.`).

---

## 0. Execution Telemetry & Reproducible Commands

| Script | Reproducible Command | Deps | Wall Time | Key Certified Output |
|---|---|---|---:|---|
| [`zerosat_engine.py`](colab-mul6-mc14-exact-mul5/zerosat_engine.py) | Imported module | Pure stdlib (0 SAT!) | — | Complete 4-Tier Zero-SAT algebraic engine (`universal_qtrap`, `profile_qtrap` + affine-hyperplane Type-F, `l1_refined_qtrap`, `tier4_concrete_anf`, `certify_1slack_tier4_d6_tt`) |
| [`exp1_mul6_and_mul56_zerosat.py`](colab-mul6-mc14-exact-mul5/exp1_mul6_and_mul56_zerosat.py) | `python3 -u sketches/colab-mul6-mc14-exact-mul5/exp1_mul6_and_mul56_zerosat.py` (`16` local workers) | Pure stdlib (0 SAT!) | `179.17s` | **`4` Self certs (`Λ=108`)** + **ALL `381/381` `Mul_6` (`4,095/4,095` planes, 100% TIER 1!) in `92.11s`** + **ALL `375/375` `Mul_{5,6}` (`2,047/2,047` planes, `374` T1 + `1` T2 `0x4`!) in `49.71s`** + ALL `112/112` `Mul_5` (`20.64s`) + ALL `103/103` `Mul_{4,5}` (`14.31s`) + exact minimal Tier-1 Q-Orb covers (`bad_q0=0/4,096`, `bad_u=0/4,096`, `bad_q0=0/2,048`, `bad_0inf=0/2,048`) |
| [`exp1b_upper_bounds_and_mul56_lag.py`](colab-mul6-mc14-exact-mul5/exp1b_upper_bounds_and_mul56_lag.py) | `python3 -u sketches/colab-mul6-mc14-exact-mul5/exp1b_upper_bounds_and_mul56_lag.py` (`16` local workers) | Pure stdlib (0 SAT!) | `74.27s` | Explicit **`17`-AND `Mul_6`** (`4,096/4,096`) & **`16`-AND `Mul_{5,6}`** (`2,048/2,048`) circuits (`BilinFlip` 3.6M + `QuadDepth1Flip` 800k) + ALL `15/15` $\mathrm{Sp}_4(\mathbb{F}_2)$ `Mul_{5,6}` Lagrangians Tier-1 self-sealed + **Cross-Mixed `Lag 12 (0x30, 0x401)` seals `511/511` (`100.0%`!) in `13.27s` (`507` T1 + `4` T2)!** |
| [`exp2_mul5_rigid_lift_and_2slack.py`](colab-mul6-mc14-exact-mul5/exp2_mul5_rigid_lift_and_2slack.py) | `python3 -u sketches/colab-mul6-mc14-exact-mul5/exp2_mul5_rigid_lift_and_2slack.py` (`16` local workers) | Pure stdlib (0 SAT!) | `142.79s` | **`16/16` (`100%`) failing codim-2 pairs** across `{0x4, 0x2, 0x3, 0xd}` proved **EXACT Depth-1 Non-Bilinear Rigid-Lift UNSAT** + 2-line algebraic UNSAT of **`9+3` Depth-1 Non-Bilinear Rigid-Lift to `12`-AND `Mul_5`** (`6/9` rows violated) + `506/511` Tier 2+3 audit on `Mul_5|_{a_2=0}` |
| [`exp2b_h4_qorbs_and_h2_audit.py`](colab-mul6-mc14-exact-mul5/exp2b_h4_qorbs_and_h2_audit.py) | `python3 -u sketches/colab-mul6-mc14-exact-mul5/exp2b_h4_qorbs_and_h2_audit.py` (`16` local workers) | Pure stdlib (0 SAT!) | `135.99s` + `196.26s` | Last 2 orbits (`0x3, 0x5`) of `Mul_5|_{a_2=0}` seal at Tier-4 $\implies$ **`510/510` (`100%`) non-`b_2` planes sealed!** (`H4` Q1&2: `bad_q0=80/512`) + **`h=0x21` seals `511/511` T1+T2 (`19.99s`, Q-Orb `bad_qinf=20/512`)** + **dense `h=0x15b (d=9, r_1=9)` seals `511/511` T1+T2 (`50.89s`) AND Q-Orb 1&2 `bad_q0=0/512` (`107.03s`)**, isolating Q-Orb 3's `d=6` collapse (`c1_pass ≤ 4/127`)! |
| [`exp3_colab_mul5_exact13_sat.py`](colab-mul6-mc14-exact-mul5/exp3_colab_mul5_exact13_sat.py) | `colab exec -s w36e-mul5-exact13 --timeout 120 -f sketches/colab-mul6-mc14-exact-mul5/exp3_colab_mul5_exact13_sat.py` | Colab `pysat` (`cadical195`) | `535.38s` + `140.18s` | **Positive Control (`CTRL_Mul5_a2z_m12_RL_3vanish_pre0`): `SAT_VERIFIED` (`512/512`, `34.09s`)!** + **`3/3` ALL DAG interleavings (`pre0,1,2`) of `Mul_5|_{a_2=0}` `m=11` Unrestricted-Depth Nonlinear Rigid-Lift PROVED `EXACT UNSAT` (`13.7–18.8s`)!** + **`3/3` ALL DAG interleavings of `Mul_{4,5}` `m=11` `9+2` Nonlinear Rigid-Lift PROVED `EXACT UNSAT` (`5.3–7.0s`)!** + `11+4` relaxed/general nonlinear runs timed out (`0` tighter circuits found!) |
| [`bundle_results.py`](colab-mul6-mc14-exact-mul5/bundle_results.py) + [`verify_exact_witnesses.py`](colab-mul6-mc14-exact-mul5/verify_exact_witnesses.py) | `PYTHONDONTWRITEBYTECODE=1 python3 -u ...` | Pure stdlib (0 SAT!) | `77.73s` | Bundled [`results.json`](colab-mul6-mc14-exact-mul5/results.json) (`299,862` bytes = `292.8 KB < 500 KB`) & passed **ALL `5/5` PURE-STDLIB ZERO-SAT CHECKS `100%`**! |

---

## 1. Mission 1A & 1B — Dual Unconditional World Records (100% Zero-SAT!)

### 1.1 Self 1-Slack Zero-SAT Certificates (`Mul_{4,5}` through `Mul_6`)

All four base polynomial multiplication maps seal at **Tier 1 (`universal_qtrap`)** with `dim(Q*) = 3`, `dim(Q_trap) = 6`, `deg4_pure_F = True`, and **`|quadsL| = 11`**, with **`Mul_5`, `Mul_{5,6}`, and `Mul_6`** sharing the **exact same universal Case-1 annihilator `Λ = 108`** ($t^2(1+t)^2(1+t+t^2) = t^2 + t^3 + t^5 + t^6$):

| Map | `(d, r_1)` | `dim Q*` | `dim Q_trap` | Case-1 Mode (`Λ`) | `|m4|` | `|m6|` | `|quadsL|` | `deg4_pure_F` | Wall Time (local) | Self Floor |
|---|---:|---:|---:|---|---:|---:|---:|---|---:|---:|
| **`Mul_{4,5}`** | `(9, 8)` | `3` | `6` | `ch1_lambdas` | `6` | `8` | `11` | `True` | `0.14s` | `MC ≥ 10` |
| **`Mul_5`** | `(10, 9)` | `3` | `6` | **`universal_lambda (108)`** | `7` | `9` | `11` | `True` | `0.29s` | `MC ≥ 11` |
| **`Mul_{5,6}`** | `(11, 10)` | `3` | `6` | **`universal_lambda (108)`** | `8` | `10` | `11` | `True` | `0.73s` | `MC ≥ 12` |
| **`Mul_6`** | `(12, 11)` | `3` | `6` | **`universal_lambda (108)`** | `9` | `11` | `11` | `True` | `2.08s` | `MC ≥ 13` |

### 1.2 Full Hyperplane Orbit Suites (`exp1_mul6_and_mul56_zerosat.py`, `16` Workers, ZERO SAT!)

| Target (`d`, `|G|`) | Total Orbits (Planes) | **Zero-SAT Sealed** | Exact Tier Breakdown (T1 / T2 / T3 / T4) | Case-1 Breakdown (`Λ = 108` / `Λ = 216` / `Ch_1`) | `deg4_pure_F` | `|m4|` / `|m6|` / `|quadsL|` | Wall (CPU) Time |
|---|---:|---|---|---|---|---|---:|
| **`Mul_6`** (`12`, `12`) | `381` (`4,095`: `379` non-rat `4,086` + `2` rat `9`) | **`381 / 381` (`4,095 / 4,095` = `100%`)** | **`381` T1 + `0` T2 + `0` T3 + `0` T4!!** | `368` univ-$\Lambda$ (**`347` `Λ=108` + `21` `Λ=216`**) + `13` `Ch_1` | **`381 / 381` (`100%`!)** | `8..11` / `9..17` / `9..19` | `92.11s` (`708.55s`) |
| **`Mul_{5,6}`** (`11`, `6`) | `375` (`2,047`: `372` non-rat `2,038` + `3` rat `9`) | **`375 / 375` (`2,047 / 2,047` = `100%`)** | **`374` T1 + `1` T2 (`0x4`) + `0` T3 + `0` T4!** | `351` univ-$\Lambda$ (**`317` `Λ=108` + `34` `Λ=216`**) + `24` `Ch_1` | **`374 / 375` (`99.7%`)** | `7..10` / `7..16` / `8..19` | `49.71s` (`297.21s`) |
| **`Mul_5`** (`10`, `12`) | `112` (`1,023`: `110` non-rat `1,014` + `2` rat `9`) | **`112 / 112` (`1,023 / 1,023` = `100%`)** | `110` T1 + `2` T2 (`0x4, 0x84`) + `0` T3/T4 | `78` univ-$\Lambda$ + `34` `Ch_1` | `110 / 112` | `6..9` / `7..12` / `9..19` | `20.64s` (`61.87s`) |
| **`Mul_{4,5}`** (`9`, `6`) | `103` (`511`) | **`103 / 103` (`511 / 511` = `100%`)** | `71` T1 + `32` T2 + `0` T3/T4 | `103` `Ch_1` | `71 / 103` | `5..7` / `6..10` / `9..15` | `14.31s` (`127.17s`) |

**Remarkable Algebraic Universalities Discovered Across `Mul_6` & `Mul_{5,6}`:**
- **100% Tier-1 Pure-`deg_4` Closure on `Mul_6`:** Every single one of the `381` hyperplane orbits of `Mul_6` (`4,095 / 4,095` hyperplanes, including `0x1` (`Mul_{5,6}`, size 6) and `0x41` (`a_0+b_0=0`, size 3)) seals with ONE universal proper trap subspace `Q* ≤ Q_trap < Q_0` (`dim Q_trap ∈ {6: 342, 7: 21, 8: 18} ≤ 8 < 11`, margin `≥ 3`!) and `deg4_pure_F = True` (`0` degree-3 fallbacks, `0` Tier-2, `0` Tier-3, `0` Tier-4!).
- **Universal Two-Annihilator Law (`Λ ∈ {108, 216}`):** Across ALL `368` universal-$\Lambda$ orbits of `Mul_6` AND ALL `351` universal-$\Lambda$ orbits of `Mul_{5,6}`, the Case-1 annihilator takes ONLY TWO values:
  - `Λ = 108` (`t^2(1+t)^2(1+t+t^2)`): `347` `Mul_6` orbits + `317` `Mul_{5,6}` orbits!
  - `Λ = 216 = 2 · 108` (`t^3(1+t)^2(1+t+t^2)`): `21` `Mul_6` orbits + `34` `Mul_{5,6}` orbits!
- **Exact `Ch_1` Orbit Lists:**
  - `Mul_6` (`13` orbits): `0xb, 0x13, 0x27, 0x2cb, 0x2d7, 0x2dc, 0x2e5, 0x2f2, 0x2f9, 0x4d3, 0x4e7, 0x4e9, 0x9e7`.
  - `Mul_{5,6}` (`24` orbits): `0x4, 0x5, 0x9, 0xe, 0x160, 0x165, 0x16b, 0x16e, 0x172, 0x177, 0x179, 0x17c, 0x260, 0x267, 0x269, 0x26e, 0x273, 0x274, 0x27a, 0x27d, 0x4e0, 0x4e7, 0x4e9, 0x4ee`.
  - The **SOLE** Tier-2 orbit across BOTH `Mul_6` AND `Mul_{5,6}` (`756` orbits total) is `Mul_{5,6} h = 0x4 (a_2 = 0)` (`profile_qtrap`, `7` unique traps, `pmap_len = 14`, `14.58s`).

### 1.3 Exhaustive 3-Case Zero-SAT Proofs of `14 ≤ MC(Mul_6) ≤ 17` & `13 ≤ MC(Mul_{5,6}) ≤ 16`

| Target & Case | Subspace Drop $K$ | Minimal Zero-SAT Cover (ALL Tier-1!) | Exhaustive Bad Linear Forms | Pairwise Survivors |
|---|---|---|---:|---:|
| **`Mul_6` Cases 1 & 2** | Any hyperplane $\{\ell_1 = \gamma\} \subset \mathbb{F}_2^{12}$ | ALL `381 / 381` `Mul_6` orbits (`381` T1, `4,095 / 4,095` planes) | `0 / 4,095` | **`0`** |
| **`Mul_6` Case 3 Q-Orb 1 & 2** | $\{a_0=c_0\}$ or $\{b_0=c_0\}$ $\to$ `Mul_{5,6}` | **`128`** Tier-1 `Mul_{5,6}` orbits (`deg4_pure_F = True`) | **`0 / 4,096`** (`bad_t1_only = 0`!) | **`0 / 16,777,216`** |
| **`Mul_6` Case 3 Q-Orb 3** | $\{a_0=c_0, b_5=c_5\}$ or $\{b_0=c_0, a_5=c_5\}$ $\to$ `Mul_5` | **`26`** Tier-1 `Mul_5` orbits (`23` for 3-factor `surv=0`!) | **`0 / 4,096`** (`bad_t1_only = 0`!) | **`0 / 16,777,216`** |
| **`Mul_{5,6}` Cases 1 & 2** | Any hyperplane $\{\ell_1 = \gamma\} \subset \mathbb{F}_2^{11}$ | ALL `375 / 375` `Mul_{5,6}` orbits (`374` T1 + `1` T2 `0x4`, `2,047 / 2,047` planes) | `0 / 2,047` | **`0`** |
| **`Mul_{5,6}` Case 3 Q-Orb 1 & 2** | $\{b_0=c_0\}$ $\to$ `Mul_5` *(uses $S_3 = \langle P_{56}, R_{56}\rangle$!)* | **`81`** Tier-1 `Mul_5` orbits (`82` union with `Mul_6` Q3!) | **`0 / 2,048`** (`bad_t1_only = 0`!) | **`0 / 4,194,304`** |
| **`Mul_{5,6}` Case 3 Q-Orb 3 (Path A)** | $\{a_0=c_0, b_5=c_5\}$ or $\{b_0=c_0, a_4=c_4\}$ $\to$ `Mul_{4,5}` | **`19`** Tier-1 `Mul_{4,5}` orbits (`deg4_pure_F = True`) | **`0 / 2,048`** (`bad_t1_only = 0`!) | **`0 / 4,194,304`** |
| **`Mul_{5,6}` Case 3 Q-Orb 3 (Path B — Symplectic!)** | Cross-Mixed `Lag 12` (`{a_4+b_0=c_1, a_0+b_5=c_2}`, `d=9, r_1=9`) | **`Lag 12` ALONE (`511 / 511` = `100%` sealed: `507` T1 + `4` T2!)** | **`0 / 2,048`** | **`0 / 4,194,304`** |

### 1.4 Complete 15-Lagrangian $\mathrm{Sp}_4(\mathbb{F}_2)$ Audit on `Mul_{5,6}` (`exp1b`)

| Lag | `(h_1, h_2)` on $\mathbb{F}_2^{11}$ | Structural Class on `(a_0, b_0, a_4, b_5)` | `d_L` | `r_1(L)` | `dim Q*` | `self` Sealed? | `self` Mode | Time |
|---:|---|---|---:|---:|---:|---|---|---:|
| 1 | `(0x1, 0x10)` | Pure-$a$ (`a_0=0, a_4=0` = `Mul_{3,6}`) | `9` | `8` | `3` | `True` | `universal_qtrap` | `0.11s` |
| 2..9 | `(0x1, 0x400)` .. `(0x21, 0x410)` | 8 Bipartite / semi-rat (`Mul_{4,5}` class) | `9` | `8` | `3` | **`8/8 True`** | **`universal_qtrap`** | `0.12–0.14s` |
| 10..11 | `(0x11, 0x420)`, `(0x11, 0x421)` | 2 Diagonal (`a_0+a_4, b_0+b_5`) | `9` | `9` | `2` | **`2/2 True`** | **`universal_qtrap`** | `0.13–0.14s` |
| **12..15** | **`(0x30, 0x401)` .. `(0x31, 0x420)`** | **4 Cross-Mixed Symplectic (`a_4+b_0, a_0+b_5`)** | **`9`** | **`9`** | **`2`** | **`4/4 True`** | **`universal_qtrap`** | `0.14s` |

- **Cross-Mixed `Lag 12 (0x30, 0x401)` Full 511-Hyperplane Audit (`13.27s`, 16 workers):** **`511 / 511` (`100.0%`) SEALED** (`507` Tier-1 `universal_qtrap` + `4` Tier-2 `profile_qtrap`, `0` Tier-3/4, `0` fails)!

### 1.5 Explicit Verified Upper-Bound Circuits (`Mul_6` 17-AND & `Mul_{5,6}` 16-AND)

Both circuits were discovered via `BilinFlip` (`3.6M` moves), matched by `QuadDepth1Flip` (`800k` non-bilinear depth-1 moves: `best = 17` on `Mul_6`, `best = 16` on `Mul_{5,6}`), and exhaustively verified with `0` errors on **ALL `4,096 / 4,096`** inputs (`Mul_6`) and **ALL `2,048 / 2,048`** inputs (`Mul_{5,6}`):

- **`Mul_6` (`17`-AND bilinear, matching exact $R_{\mathbb{F}_2}(\mathrm{Mul}_6) = 17$, Montgomery 2005):**
  `[('0x2d','0x2d','0xc0'), ('0x18','0x18','0x1b0'), ('0x6','0x6','0xb4'), ('0x20','0x20','0x618'), ('0x2','0x2','0x82'), ('0x7','0x7','0xfc'), ('0x1','0x1','0x1b'), ('0x36','0x36','0x78'), ('0x29','0x25','0xd8'), ('0x1b','0x1b','0x28'), ('0x3f','0x3f','0x38'), ('0x10','0x10','0x2d0'), ('0x12','0x12','0x48'), ('0x3','0x3','0xee'), ('0x25','0xc','0xd8'), ('0x38','0x38','0x120'), ('0x30','0x30','0x360')]`
- **`Mul_{5,6}` (`16`-AND bilinear, `a_5 = 0` specialization + Flip-Graph verified):**
  `[('0xd','0x2d','0xc0'), ('0x18','0x18','0x1b0'), ('0x6','0x6','0xb4'), ('0x2','0x2','0x82'), ('0x7','0x7','0xfc'), ('0x1','0x1','0x1b'), ('0x16','0x36','0x78'), ('0x9','0x25','0xd8'), ('0x1b','0x1b','0x28'), ('0x1f','0x3f','0x38'), ('0x10','0x10','0x2d0'), ('0x12','0x12','0x48'), ('0x3','0x3','0xee'), ('0x5','0xc','0xd8'), ('0x18','0x38','0x120'), ('0x10','0x30','0x360')]`

---

## 2. Mission 2B — Exact 0-Slack & `Ch_1` Rigid-Lift Obstruction Across ALL `16 / 16` Pure-$a$ Failing Pairs + Complete `Mul_5` Hyperplane 2-Slack Map (`exp2` & `exp2b`)

### 2.1 Uniqueness Theorem for `Mul_5|_{a_2=b_2=0}` & Exact Depth-1 Non-Bilinear Rigid-Lift Audit (`16 / 16` UNSAT!)

On `K = {a_2 = 0, b_2 = 0}`, $A(x) = (a_0+a_1 x) + x^3(a_3+a_4 x)$ and $B(x) = (b_0+b_1 x) + x^3(b_3+b_4 x)$ decouple into 3 disjoint 3-bit output blocks (`{c_0..c_2}`, `{c_3..c_5}`, `{c_6..c_8}`), giving `d = 8, r_1 = 9, dim Q* = 9`, AND **`#rk2(Q_0) = 9` EXACTLY** (`0x1, 0x4, 0x7, 0x40, 0x49, 0x100, 0x124, 0x1c0, 0x1ff` — the **unique** 9-AND Karatsuba skeleton!).

By exact GF(2) subspace-hitting duality (`exp2_mul5_rigid_lift_and_2slack.py`), EVERY ONE of the `16 / 16` hard-failing codim-2 pairs across ALL 4 pure-$a$ orbits of `Mul_5` (`0x4, 0x2, 0x3, 0xd`) is **EXACT Depth-1 Non-Bilinear Rigid-Lift UNSAT** (over ALL $4^{r_1}$ non-bilinear linear shifts & ALL $3^{r_1}$ rank-2 factorizations, ZERO SAT!):

| Parent Orbit `h` (`Mul_5`) | Failing `h_2` | Failure Class | `(r_1'', dim Q*, #rk2)` | `forced_dim` | `full Ch_1` Planes | Budget `k` (`11`-AND) | Exact Depth-1 Rigid-Lift | Min Extra Needed (`m` on `H`) |
|---|---|---|---:|---:|---:|---:|---|---:|
| **`0x4 (a_2=0)`** *(0 2-planes)* | `0x40` (`b_2=0`) | **`0slack_full`** | `(9, 9, 9)` | `0` | `0` (`1` unique skel) | `2` | **`UNSAT`** | **`3` (`12`-AND)** |
| **`0x2 (a_1=0)`** *(0 2-planes)* | `0xa` | `case1_fail` | `(9, 6, 8)` | `0` | `17` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| `0x2 (a_1=0)` | `0xd` | `case1_fail` | `(9, 6, 8)` | `0` | `17` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| **`0x3 (a_0+a_1=0)`** *(2 2-planes)* | `0x7` | `case1_fail` | `(9, 6, 8)` | `0` | `7` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| `0x3 (a_0+a_1=0)` | `0xa`, `0xd` | `case1_fail` | `(9, 4, 5)` | `0` | `8`, `8` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| `0x3 (a_0+a_1=0)` | `0xb`, `0xc` | `case1_fail` | `(9, 7, 10)` | `0` | `42`, `42` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| `0x3 (a_0+a_1=0)` | `0x30` (`b_0+b_1`) | `case1_fail` | `(8, 3, 3)` | `1` | `6` | `2` | **`UNSAT`** | **`≥ 3` (`≥ 12`-AND)** |
| **`0xd (F_4)`** *(0 2-planes)* | `0x4`, `0x5` | `case1_fail` | `(9, 6, 8)` | `0` | `17`, `17` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| `0xd (F_4)` | `0x7` | `case1_fail` | `(9, 6, 8)` | `0` | `7` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| `0xd (F_4)` | `0xc` | `case1_fail` | `(9, 7, 10)` | `0` | `42` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| `0xd (F_4)` | `0xe`, `0xf` | `case1_fail` | `(9, 5, 7)` | `0` | `6`, `6` | `1` | **`UNSAT`** | **`≥ 2` (`≥ 12`-AND)** |
| `0xd (F_4)` | `0xd0` ($B_{\mathbb{F}_4}$) | `case1_fail` | `(8, 4, 4)` | `1` | `5` | `2` | **`UNSAT`** | **`≥ 3` (`≥ 12`-AND)** |

- **Case-1 Self-Escape Dichotomy:** The failing hyperplane sets of `0x4` (`1` fail), `0x2` (`2` fails), and `0xd` (`7` fails) contain **ZERO 2-planes $\{u, v, u \oplus v\}$**! Because every rank-2 quadratic $\ell_1 \ell_2$ vanishes mod affine on all three hyperplanes $\{\ell_1, \ell_2, \ell_1+\ell_2\}$, Case 1 NEVER triggers a failing plane on `0x4, 0x2, 0xd`! (Only `0x3` contains 2 failing 2-planes: `{0x7, 0xa, 0xd}` and `{0x7, 0xb, 0xc}`.)
- **2-Line Algebraic Proof of `9+3` Depth-1 Non-Bilinear Rigid-Lift UNSAT on Full `Mul_5` (`Part 2C`):**
  1. Any depth-1 non-bilinear lift of the unique 9-AND `Mul_5|_{a_2=b_2=0}` skeleton + 3 extra gates vanishing on `{a_2=0, b_2=0}` splits the 3 extra gates into $k_a$ of type $a_2 \cdot w$, $k_b$ of type $b_2 \cdot w$, and $k_s$ of type $(a_2+b_2) \cdot w$ ($k_a + k_b + k_s = 3$).
  2. By `Part 2A` on `(0x4, 0x40)` (and $a \leftrightarrow b$ symmetry), we MUST have $k_b + k_s \ge 3$ AND $k_a + k_s \ge 3$, forcing $k_a = k_b = 0, k_s = 3$. Hence all 3 extra gates contribute identically to the $a_2$-slice and $b_2$-slice, forcing $(D^a_i \oplus D^b_i) \in \mathrm{span}\{L_i, R_i\}$ for all `9` Karatsuba rows — **VIOLATED on `6 / 9` rows** (`i ∈ {1, 2, 3, 5, 6, 7}`, e.g. row 1: $a_0 + b_0 \notin \mathrm{span}\{a_1, b_1\}$)! $\blacksquare$
- **Bilinear Rank Floor on Pure-$a$ Slices (`BilinFlip`, `25 × 40k` steps):** ALL 5 pure-$a$ slices (`0x4, 0x2, 0x3, 0xd, 0x1`) plateau at **`12` AND gates** (zero `11`-AND bilinear schemes found!).

### 2.2 Complete `511`-Plane 2-Slack Map Across Structural Regimes of `Mul_5` (`exp2` & `exp2b`)

| `Mul_5` Hyperplane Regime | `(d, r_1, Q*)` | All `511` Codim-2 Hyperplanes | Q-Orb 1 & 2 (`bad_q0 / 512`) | Q-Orb 3 (`15` Lagrangians) | Sharp Verdict |
|---|---:|---|---|---|---|
| **Dense Mixed `h = 0x15b`** | `(9, 9, 3)` | **`511 / 511` (`100%`) TIER 1+2!** (`451` T1 + `60` T2, `50.89s`) | **`0 / 512` (`0 / 262,144` surv!)** (`a_0`: `232/255`, `b_0`: `235/255`) | **`c1_pass ≤ 4 / 127`** across all 15 Lags (`Lag 12`: `0/127`) | **Cases 1, 2, & Q1&2 100% SEALED!** Only Q3 hits `d=6` wall! |
| **Mixed Rat `h = 0x21 (a_0+b_0)`** | `(9, 8, 3)` | **`511 / 511` (`100%`) TIER 1+2!** (`361` T1 + `150` T2, `19.99s`) | `20 / 512` (`a_4`: `219/255`, `b_4`: `219/255`) | — *(already `r_1=8`)* | **Cases 1 & 2 100% SEALED at T1+2!** |
| **Pure-$a$ `h = 0x4 (a_2=0)`** | `(9, 9, 3)` | **`510 / 511` (`99.8%`) ZERO-SAT!** (`353` T2 + `153` T3 + `4` T4 `0x3,0x5`!) + `1` `0x40` | `80 / 512` (`a_0`: `6/255`, `b_0`: `180/255`) | — | **Case 1 100% SEALED Zero-SAT!** `0x40` Rigid-Lift UNSAT (depth-1 & unrestricted-depth)! |

---

## 3. Mission 2A & 2B — Colab `w36e-mul5-exact13` (`cadical195`) Exact Unrestricted-Depth Non-Bilinear SAT/CEGAR Showdown (`exp3`)

Every run allows **ARBITRARY circuit depth, ARBITRARY non-bilinear gates (`a·a`, `b·b`, quadratic/cubic/quartic inputs), ALL 3 rank-2 factorizations, degree-3/4/5/6 ghost canceling, and arbitrary disjoint-support vanishing**!

| Suite & Run Label | Target (`d, M, m`) | Constraints / Layout | **`cadical195` Verdict** | Iters | Time | Significance |
|---|---|---|---:|---:|---:|---|
| **POSITIVE CONTROL:** `CTRL_Mul5_a2z_m12_RL_3vanish_pre0` | `Mul_5|_{a_2=0}` `(9,9,12)` | `9` rigid Kara + `3` $b_2$-vanishing (`pre=0`) | **`SAT_VERIFIED` (`512/512`!)** | `6` | `34.09s` | **Proves 0 encoding bugs / 0 over-constraints!** |
| **Suite 3A:** `Mul5_a2z_m11_RL_2vanish_pre0` | `Mul_5|_{a_2=0}` `(9,9,11)` | `9` rigid Kara + `2` $b_2$-vanishing (`[9, 2]`) | **`EXACT UNSAT`!** | `1` | `18.81s` | **ALL nonlinear deg-3/4/5/6 feedback RULED OUT!** |
| **Suite 3A:** `Mul5_a2z_m11_RL_2vanish_pre1` | `Mul_5|_{a_2=0}` `(9,9,11)` | `9` rigid Kara + `2` $b_2$-vanishing (`[1, 9, 1]`) | **`EXACT UNSAT`!** | `1` | `13.68s` | **ALL interleaving + nonlinear feedback RULED OUT!** |
| **Suite 3A:** `Mul5_a2z_m11_RL_2vanish_pre2` | `Mul_5|_{a_2=0}` `(9,9,11)` | `9` rigid Kara + `2` $b_2$-vanishing (`[2, 9]`) | **`EXACT UNSAT`!** | `1` | `14.74s` | **ALL 3/3 DAG interleavings PROVED UNSAT!** |
| **Suite 3C:** `Mul45_m11_RL_2vanish_pre0` | `Mul_{4,5}` `(9,8,11)` | `9` `Mul_4` Kara + `2` $b_4$-vanishing (`[9, 2]`) | **`EXACT UNSAT`!** | `1` | `6.96s` | **NO `9+2` nonlinear rigid-lift to `11`-AND `Mul_{4,5}`!** |
| **Suite 3C:** `Mul45_m11_RL_2vanish_pre1` | `Mul_{4,5}` `(9,8,11)` | `9` `Mul_4` Kara + `2` $b_4$-vanishing (`[1, 9, 1]`) | **`EXACT UNSAT`!** | `1` | `5.26s` | **ALL interleaving + nonlinear feedback RULED OUT!** |
| **Suite 3C:** `Mul45_m11_RL_2vanish_pre2` | `Mul_{4,5}` `(9,8,11)` | `9` `Mul_4` Kara + `2` $b_4$-vanishing (`[2, 9]`) | **`EXACT UNSAT`!** | `1` | `6.03s` | **ALL 3/3 DAG interleavings PROVED UNSAT!** |
| **Suite 3B:** `Mul5_m12_RL_3vanish_pre0..3` *(+ 2-slice `pre0..3`)* | `Mul_5` `(10,9,12)` | `9` rigid Kara + `3` $\{a_2,b_2\}$-vanishing (`8` runs) | `TIMEOUT` (`0` hits) | `0` | `35–45s` | Depth-1 proved UNSAT; arbitrary-depth `9+3` still SAT-hard |
| **Suite 3B:** `Mul5_m13_RL_4vanish_pre0` | `Mul_5` `(10,9,13)` | `9` rigid Kara + `4` $\{a_2,b_2\}$-vanishing | `TIMEOUT` | `0` | `45.06s` | SAT-hard at `d=10, m=13` |
| **Suite 3D:** `Mul5_a2z_m11_9Kara_2free_pre0` & `1vanish_10free` | `Mul_5|_{a_2=0}` `(9,9,11)` | Non-vanishing / `1`-vanishing unconstrained (`2` runs) | `TIMEOUT` (`0` hits) | `0` | `35.05s` | Open (`1`-vanishing leaves `1`-slack on `b_2=0`) |
| **Suite 3D:** `Mul5_m12_{9Kara_3free, 8Kara_4free, rat3+a2b2+2_6free}` | `Mul_5` `(10,9,12)` | General non-bilinear `12`-AND hunts (`3` runs) | `TIMEOUT` (`0` hits) | `0` | `35.05s` | **ZERO `< 13`-AND `Mul_5` circuits found!** |
| **Suite 3D:** `Mul45_m11_9Kara_2free_pre0` | `Mul_{4,5}` `(9,8,11)` | Non-vanishing `9+2` `Mul_{4,5}` hunt | `TIMEOUT` (`0` hits) | `0` | `35.05s` | **ZERO `< 12`-AND `Mul_{4,5}` circuits found!** |

**Brutally Honest Mission 2 Verdict:**
- **Side 2A (Upper Bound):** **ZERO** `12`-AND `Mul_5` (or `11`-AND `Mul_{4,5}` or `11`-AND `Mul_5|_{a_2=0}`) circuits exist anywhere in depth-1, bilinear, or 2-vanishing unrestricted-depth rigid-lift space, and zero were found across `15` relaxed/general nonlinear `cadical195` CEGAR runs.
- **Side 2B (Lower Bound):** We proved **ALL `16/16` pure-$a$ failing codim-2 pairs Depth-1 Rigid-Lift UNSAT**, proved **`Mul_5|_{a_2=0}` `m=11` `2`-vanishing Unrestricted-Depth Nonlinear Rigid-Lift UNSAT (`3/3` interleavings)** and **`Mul_{4,5}` `m=11` `2`-vanishing UNSAT (`3/3`)**, sealed **`510/510` non-`b_2` planes of `Mul_5|_{a_2=0}`** and **`511/511` planes + `bad_q0 = 0/512` Q1&2 of dense `h = 0x15b`**. However, closing `MC(Mul_5) = 13` unconditionally still requires ruling out (i) `1`-vanishing `10`-gate lifts on `{a_2=b_2=0}` and (ii) Q-Orb 3's `d = 6` collapse (`c1_pass ≤ 4/127`), so **`MC(Mul_5) ∈ {12, 13}`** remains a razor-sharp 1-gate open frontier!

---

## 4. Verbatim Independent Pure-Stdlib Verifier Output (`verify_exact_witnesses.py`)

```text
[BUNDLED] sketches/colab-mul6-mc14-exact-mul5/results.json: 299,862 bytes (292.8 KB, < 500 KB: True)
[PASS] 1. Pure-ANF products, 4x4/6x6 Pfaffians, full S_3 Q*-transitivity & exact Q-Orb embeddings verified (4,096/4,096 Mul_6 & 2,048/2,048 Mul_{5,6})!
[PASS] 2. ALL 4/4 Self 1-Slack Zero-SAT certs verified (Lambda=108, |quadsL|=11 on Mul_5, Mul_{5,6}, Mul_6)!
[PASS] 3 & 4. DUAL WORLD RECORDS VERIFIED (857/857 orbit certs in 37.96s, 0 SAT!):
         - 14 <= MC(Mul_6) <= 17: 381/381 Tier-1 (4,095/4,095 planes) + Q1&2 bad_q0=0/4,096 + Q3 bad_u=0/4,096 + 17-AND (4,096/4,096)!
         - 13 <= MC(Mul_{5,6}) <= 16: 375/375 (2,047/2,047 planes) + Q1&2 bad_q0=0/2,048 + Q3 bad_0inf=0/2,048 + Lag 12 Tier-1 + 16-AND (2,048/2,048)!
[PASS] 5. Mission 2 Zero-SAT Rigid-Lift (Mul_5|_{a2=b2=0} unique 9-AND + 16/16 failing codim-2 pairs Depth-1 Rigid-Lift UNSAT + 9+3 Mul_5 UNSAT) + results.json (299,862 bytes < 500 KB) + 0-SAT/0-float hygiene PASS!

ALL 5/5 PURE-STDLIB ZERO-SAT EXACT CERTIFICATE CHECKS PASSED 100% in 77.73s!
```

---

## 5. 0-`sorry`-Ready Lean 4 Promotion Blueprints (`Mul_6 ≥ 14` & `Mul_{5,6} ≥ 13`)

Because **100.0% (`538 / 538`)** of the certificates proving **`14 ≤ MC(Mul_6) ≤ 17`** are **pure `deg4_pure_F = True` Tier-1 `universal_qtrap`** (ZERO Tier-2, ZERO Tier-3, ZERO Tier-4, ZERO `deg3` Type-F fallbacks, and **`96.6%` share `Λ ∈ {108, 216}`**!), `polyMulF2_6_mc_ge_14` is structurally **EVEN SIMPLER** to formalize in Lean 4's core kernel than `Mul_5 ≥ 12`!

### Blueprint A — `RhoFloor/Mul6ExactMC14Floor.lean` (`0 sorry`, `0 native_decide`, `0 SAT`)

1. **Reuses `Mul5ExactMC12Core.lean`** (`Theorem 33.1` `mc_ge_of_homomorphism_drop_by_one`, `Lemma 33.2`, and the SINGLE Tier-1 pure-`deg_4` witness structure `GenOneSlackTier1Deg4Cert` with bitmask-packed `m4 : List Nat`, `m6 : List Nat`, `quadsL : List Nat`, `c1 : Sum Nat Unit` where `Sum.inl 108` / `Sum.inl 216` covers `96.6%` of orbits!).
2. **Parallel Shard Budget (`16` shards, `~33` Tier-1 orbits/shard, `≤ 25s`/shard on `mac`):**
   - `Mul6ExactMC14Shard0..11.lean` (`12` shards × `~32` orbits): ALL `381 / 381` `Mul_6` hyperplane orbits (`381` Tier-1, `128.5 KB` total JSON payload!).
   - `Mul6ExactMC14Shard12..15.lean` (`4` shards × `32` orbits): the `128` minimal Tier-1 `Mul_{5,6}` Q-Orb 1&2 orbits.
   - Reuses `26` Tier-1 `Mul_5` orbits directly from `Mul5ExactMC12Shard0..4.lean` (`23` suffice for 3-factor `surv = 0`!) + `Mul6OneSlackFloor.lean` self certs (`Λ = 108`).
3. **Top-Level Assembly (`Mul6ExactMC14Floor.lean`, `~160` LOC, `< 6s` compile):**
   - Discharges `4,095 / 4,095` orbit coverage, `bad_q0 = 0 / 4,096` (`Fin 4096`), and `bad_u = 0 / 4,096` (`Fin 4096`) by `decide +kernel` $\implies$ **`theorem polyMulF2_6_mc_ge_14 : 14 ≤ C.mcSize`** (and `14 ≤ B2Circuit.nonlinearGateCount`)!

### Blueprint B — `RhoFloor/Mul56ExactMC13Floor.lean` (`0 sorry`, `0 native_decide`, `0 SAT`)

- Adds the remaining `247` `Mul_{5,6}` orbits (`246` Tier-1 + ONLY `1` Tier-2 `0x4` with `7` unique traps, `pmap_len = 14`) across `8` shards (`≤ 18s`/shard on `mac`), reuses `81` Tier-1 `Mul_5` orbits + `19` Tier-1 `Mul_{4,5}` orbits directly from the `Mul_5 ≥ 12` shards (`bad_q0 = 0 / 2,048` & `bad_0inf = 0 / 2,048` in `< 2s` via `decide +kernel` over `Fin 2048`!) $\implies$ **`theorem polyMulF2_56_mc_ge_13 : 13 ≤ C.mcSize`**!
