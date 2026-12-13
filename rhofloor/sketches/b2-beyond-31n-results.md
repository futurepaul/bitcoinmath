# Wave 27A (Sketch 19) — Full Reproducible Colab LP/MILP Results, Exact `Fraction` Certificates, Obstruction Gadgets & Lean 4 Blueprint

- **Companion Executive Sketch:** [`19-b2-beyond-31n-rewiring.md`](19-b2-beyond-31n-rewiring.md)
- **Self-Contained Colab Scripts & Cert JSON:** [`colab-b2-31n/`](colab-b2-31n/)
  - [`colab_rq_diamond_search.py`](colab-b2-31n/colab_rq_diamond_search.py) — Main `|R(Q)|` + Paul's `N6` Quadratic-Disperser & Affine-Disperser HiGHS MILP/LP co-evolution suite (`493` hardened cases + `963` zero-shortcut explicit depth-3 cases + `3,200` programmatically verified N1–N6 Attacker DAGs).
  - [`verify_exact_cert.py`](colab-b2-31n/verify_exact_cert.py) — 100% pure Python stdlib (`fractions.Fraction`, **zero** `numpy`/`scipy`) independent certificate verifier (tested on Colab T4 with `numpy`/`scipy` explicitly blocked in `sys.modules`).
  - [`b2_engine.py`](colab-b2-31n/b2_engine.py) & [`colab_coevolution.py`](colab-b2-31n/colab_coevolution.py) — Independent matching-`Q` symbolic `B_2` gate-elimination engine & calibration/ablation suite (`193` adversarial gadgets).
  - [`results.json`](colab-b2-31n/results.json) — Machine-readable exact rational output (`16 KB`) from the final hardened Colab T4 run (`69.65s`).
- **Compute Environment:** All LP/MILP solving, DAG enumeration, and exact-`Fraction` pool verification ran strictly on **Google Colab T4** (Python `3.13.18`, `scipy 1.16.3` HiGHS MILP/LP, `numpy 2.4.6`; zero heavy CPU on local Linux; zero `mac`/Lean touches).

---

## 1. Reproducible Colab LP/MILP Ablation Tables

### 1.1 Part I — Quadratic Dispersers (`|R(Q)|` Potential + Paul's Rule `N6`, `colab_rq_diamond_search.py`)

Potential over normalized circuits `(C, Q)`:
$$\Phi(C, Q) \;=\; w_{\text{and}} g_{\text{and}} + w_{\text{xor}} g_{\text{xor}} + \alpha_I i_{\text{active}} + \alpha_R |R(Q) \cap \operatorname{Act}(C)| + \lambda_{C_T} C_T - \beta_{\text{fx}} |I_1^{\text{fx}}| - \beta_{\text{fa}} |I_1^{\text{fa}}| - \beta_{r_1} |I_1^R|.$$
Soundness inequalities enforced in both HiGHS MILP/LP and pure-`Fraction` verifier:
- `0 ≤ w_and, w_xor ≤ 1`; `α_I, α_R, λ_CT, β_fx, β_fa, β_r1 ≥ 0`
- `β_r1 ≤ min(β_fx, β_fa)` (marking `I_1^{free} → I_1^R` never increases potential)
- `α_I ≥ max(β_fx, β_fa)` (dead `I_1^{free}` stability)
- `min(w_and, w_xor) ≥ max(β_fx, β_fa) + λ_CT` (External Constant-Flux Lemma)
- `w_xor ≥ β_fx + 2 λ_CT` (Normalization `N4` / Rule 0 stability)
- `w_xor + α_I ≥ β_fx + λ_CT` (Normalization `N6` / Paul's Fan-Out-`k` `XOR` Diamond Erasure stability)

Effective asymptotic bound per `ΔS = 1`: `γ = Γ - α_I - (1/2) λ_CT`, yielding `|C_0| ≥ γ · n - (γ + α_I + (1/2) λ_CT) · d` on any `(n, n, 2^d)`-quadratic disperser.

| Suite ID | Configuration | Cases | Moves Selected `(const / aff / quad / rew / 2var)` | Exact `γ` | Float `γ` | Exact Optimal Params `(w, α_I, α_R, λ_CT, β_fx, β_fa, β_r1)` | Exact `Fraction` Verified? |
|---|---|---:|---|---:|---:|---|:---:|
| **`QD-0`** | Aff-Only (no Quad, no `N6`) | 82 | `46 / 9 / 0 / 0 / 27` | **`3`** | `3.000000` | `((1,1), 10, 0, 0, 0, 0, 0)` | **PASS** |
| **`QD-0b`** | Aff + `M3a` Rewire + `N6` (**NO Quad**) | 82 | `44 / 10 / 0 / 0 / 28` | **`3`** | `3.000000` | `((1,1), 10, 0, 0, 0, 0, 0)` | **PASS** |
| **`QD-1`** | Aff + Quad `\|R(Q)\|` (**NO `N6`**, `1-var`) | 493 | `432 / 32 / 29 / 0 / 0` | **`19/6`** | `3.166667` | `((1,1), 10, 1/6, 0, 1/6, 1/6, 0)` | **PASS** |
| **`QD-2`** | Aff + Quad `\|R(Q)\|` + **Paul's `N6`** (`1-var`, `α_I ≤ 10`) | 493 | `434 / 34 / 25 / 0 / 0` | **`16/5`** | `3.200000` | `((1,1), 10, 1/5, 0, 2/5, 2/5, 1/5)` *(pre-Co-Ev)* | **PASS** |
| **`QD-2-TIGHT`** | Aff + Quad `\|R(Q)\|` + **Paul's `N6`** (`1-var`, `α_I ≤ 2`) | 493 | `418 / 34 / 41 / 0 / 0` | **`16/5`** | `3.200000` | `((1,1), 2, 1/5, 0, 2/5, 2/5, 1/5)` *(snaps to `β_r1=0` in Co-Ev)* | **PASS** |
| **`QD-2-MIN-aI18`** | Aff + Quad `\|R(Q)\|` + **Paul's `N6`** (`1-var`, **`α_I ≤ 9/5`**) | 493 | `416 / 34 / 43 / 0 / 0` | **`16/5`** | `3.200000` | **`((1,1), 9/5, 1/5, 0, 1/5, 1/5, 0)` (`Γ = 5`!)** | **PASS** |
| **`QD-3`** | Full + `N6` + `M3a` Rewire + `2-var` (equal weights) | 493 | `357 / 34 / 32 / 0 / 70` | **`16/5`** | `3.200000` | `((1,1), 2, 1/5, 0, 2/5, 2/5, 1/5)` | **PASS** |
| **`QD-4`** | Full + `N6` + `M3a` Rewire + `2-var` (**FREE `(w_and, w_xor)`**) | 493 | `357 / 34 / 32 / 0 / 70` | **`16/5`** | `3.200000` | `((1,1), 2, 1/5, 0, 2/5, 2/5, 1/5)` | **PASS** |
| **`QD-2-EXPLICIT`** | **ZERO-SHORTCUT** (`use_n6_savings=False`, all `C_1, C_2, D, D_1, 3G` explicit, `1-var`!) | **963** | `760 / 9 / 194 / 0 / 0` | **`16/5`** | **`3.200000`** | **`((1,1), 2, 1/5, 0, 1/5, 1/5, 0)`** | **PASS** |

### 1.2 Part I-B — Adversarial Referee ↔ 3,200-DAG Attacker Co-Evolution Trace

The Attacker generates **`3,200` unique programmatically verified `N1–N6`-normalized local `B_2` DAGs** (explicitly WITHOUT the false `N6b` 3-gate filter — every `M → B → G_x` 3-gate chain is INCLUDED and tested!), spanning:
- `SYS_D3_*`: All legal non-`N6` depth-3 consumer pairs `(C_1, C_2)` of `B = M ⊕ z` and `B = (¬M) ∧ z` (`C_1, C_2 ∈ {XOR, AND_c0, AND_c1}`, `w_1, w_2 ∈ {EXT_NL, EXT_I1_FX, EXT_I1_FA, EXT_I1_R}`).
- `SYS_SHR_*`: Local sharing overlaps (`B` feeds `G_x`, `G_x` feeds `B`, shared `w_x = w_y`, `B → C → G_x`, fan-out-2 `G_x → H_1, H_2`).
- `SYS_3G_*`: All 3-gate `M → B → G_x` chains (`B ∈ {XOR, AND_NC}`, `G_x ∈ {XOR, AND_c0, AND_c1}`, `ext_deg(G_x) ∈ {1, 2}`, all 8 `(r_x, r_y, r_z)` bitmasks).
- `SYS_SHD_*` & `SYS_ANDD1_*`: Shared consumer `D = C_1 ⊕ C_2` of mixed `AND`+`XOR` consumers of `B`, plus explicit `D_1 = C_1 ⊕ v_1` (`v_1 ∈ I_1^{fx}`) cascading off `AND` consumer `C_1`.
- `RAND_DAG_*`: `2,000+` randomized 4-to-7-gate multi-troubled-gate `N1–N6`-normalized DAGs.

| Co-Ev Round | Active Referee Cases | Certified `γ` | Referee Params `(α_I, α_R, β_fx, β_fa, β_r1)` | 1-Var Attacker Violations | 2-Var Attacker Violations | Violators Added |
|---:|---:|---:|---|---:|---:|---|
| **Round 1** | 493 | `16/5` (`3.200000`) | `(2, 1/5, 2/5, 2/5, 1/5)` | `2 / 3,200` | `2 / 3,200` | `SYS_D3_XOR_r000_XOR_XOR_EXT_I1_{FX,FA}_EXT_I1_R` |
| **Round 2** | **495** | **`16/5` (`3.200000`)** | **`(2, 1/5, 1/5, 1/5, 0)`** | **`0 / 3,200`** | **`0 / 3,200`** | **CONVERGED ON 1-VAR MOVES ALONE!** |

**Why Round 1 caught 2 violations and snapped to the unique canonical vertex:**
In Round 1, the MILP returned the shifted degenerate solution `β_fx = β_fa = 2/5, β_r1 = 1/5` (which gives the same `β_fx - β_r1 = 1/5` on cases without mixed `(I_1^{free}, I_1^R)` consumers). The Attacker immediately found `SYS_D3_XOR_r000_XOR_XOR_EXT_I1_FX_EXT_I1_R`, where `B = M ⊕ z` feeds `C_1 = B ⊕ u_1` (`u_1 ∈ I_1^{fx}`) and `C_2 = B ⊕ u_2` (`u_2 ∈ I_1^R`): `N6` does NOT forbid `(C_1, C_2)` because `u_2 ∈ R(Q)`, so `quad(z ← M ⊕ 0)` loses `2β_fx + β_r1 = 1` instead of `2/5` (`5 < 26/5`)! Adding those 2 gadgets forced **`β_r1 = 0, β_fx = β_fa = 1/5`**, upon which **`3,200 / 3,200` passed on 1-var moves alone** (and **`3,197 / 3,200`** passed even with `use_n6_savings=False`, with **100% (`3/3`)** of the remaining 3 — `SYS_SHR_shared_wx_wy_XOR_r000`, `RAND_DAG_729`, `RAND_DAG_2069` — having unexpanded `ext_deg(B) = 2` on `B = M ⊕ z`)!

### 1.3 Part II — Strict Read-Once (`rdq`) Affine Dispersers Audit & Independent Matching-`Q` Engine (`b2_engine.py`)

| Engine & Suite | Description | Cases | Exact `γ` | Float `γ` | Key Parameters | Honest Interpretation |
|---|---|---:|---:|---:|---|---|
| **`colab_rq` `AFF-0`** | Affine-Only + Rewire + `N6` (no Quad) | 82 | **`3`** | `3.000000` | `α_R = β = 0` | Baseline calibration |
| **`colab_rq` `AFF-1`** | Strict `rdq` + `Δ`-Q-Graph (**arity `≤ 2` all-`Q` only**, no arity `≥ 3` all-`Q`) | 473 | **`22/7`** | `3.142857` | `α_R = 2/7, β_fx = β_fa = 1/7, β_r1 = 0` | Matches `b2_engine.py` to the exact fraction! |
| **`colab_rq` `AFF-2`** | Strict `rdq` + `Δ`-Q-Graph (**INCL. concrete ALL-`Q` arity 3, 4 & `P2b_*_r11`**) | 483 | **`3`** | `3.000000` | `β_fx = β_fa = 0` | **Sharp Affine-Disperser Obstruction!** Arity-`≥ 3` all-`Q` linear gate forces `β_free = 0` → collapses to `3.00`! |
| **`colab_rq` `AFF-3`** | Strict `rdq` (NO all-`Q` aff even at arity 2, incl. arity 2–4) | 483 | **`3`** | `3.000000` | `β_fx = β_fa = 0` | Confirms `3.00` wall without nonlocal `rdq` |
| **`b2_engine` `CAL-0A..0D`** | Brutally tightened Matching-`Q` Calibration (incl. `2*(β_fxc - β_fxbt)` BT-downgrade tax, NO Quad) | 190 | **`3`** | `3.000000` | `α_Q = β = λ_CT = 0` | Killed early `3.25` mirage cleanly! |
| **`b2_engine` `ABL-3`** | Matching-`Q` + Quad with **uniform** `I_1` (`β_q1 = β_free`) | 190 | **`3`** | `3.000000` | `β_q1 = β_free` | Blocked by Attack #2 (`P4C_attack2_qZ`)! |
| **`b2_engine` `ABL-4..8`** | Matching-`Q` + Quad + split `I_1^{free}` vs. `I_1^Q` (before `ATK9b`, excl. arity `≥ 3` all-`Q`) | 190 | **`19/6`** | `3.166667` | `α_Q = 1/3, β_free = 1/6, β_q1 = 0` | Pre-`ATK9b` matching-`Q` ceiling |
| **`b2_engine` Stage 2 Conv.** | Matching-`Q` + `193` Attacker gadgets (incl. conservative `ATK9b` `UNKNOWN → I_1^Q`, excl. arity `≥ 3` all-`Q`) | 220+193 | **`22/7`** | `3.142857` | `α_Q = 2/7, β_free = 2/7, β_q1 = 1/7` | Independently confirms `22/7` ceiling on arity-`≤ 2` `rdq`! |

---

## 2. Exact Rational LP Dual Upper-Bound Certificates (`fractions.Fraction`)

For fixed move selection `selected`, every active inequality has the form
$$\Delta S \cdot \gamma - g_{\text{and}} w_{\text{and}} - g_{\text{xor}} w_{\text{xor}} + (\Delta S - i_{\text{act}})\alpha_I - \Delta r_Q \alpha_R + (\tfrac{1}{2}\Delta S - \Delta C_T)\lambda_{C_T} - \Delta I_1^{\text{fx}}\beta_{\text{fx}} - \Delta I_1^{\text{fa}}\beta_{\text{fa}} - \Delta I_1^R \beta_{r_1} \;\le\; 0.$$
A nonnegative conic combination `∑_i y_i · row_i ≤ 0` with `comb[γ] = 1` and `comb[v] ≥ 0` for all `v ∈ {α_I, α_R, λ_CT, β_fx, β_fa, β_r1}` **unconditionally proves `γ ≤ -(comb[w_and] + comb[w_xor])`** (at `w_and = w_xor = 1`):

### 2.1 Certificate A — Exact `19/6 = 3.166667` Ceiling WITHOUT Paul's Rule `N6` (`QD-1`)
| Dual Weight `y_i` | Tight Constraint | Selected Move |
|---:|---|---|
| `1/3` | `P3a_cycle4_EXT_I1_R_r0[0]` | `const(x1=0)` |
| `1/3` | `P3b_fo2_dz2_AND_NC_EXT_I1_FX_r100[0]` | `const(x=0)` |
| `1/6` | `P3a_double_EXT_NL_GATE_EXT_NL_GATE_r00[0]` | `const(x=0)` |
| `1/6` | `P3a_cycle4_EXT_I1_FX_r0[0]` *(NO `N6`!)* | `quad(wb1<-M1^0,B1=0)` |

- **Exact Conic Sum:** `comb[γ] = 1`, `comb[w_and] = -13/6`, `comb[w_xor] = -1`, `comb[α_I] = comb[α_R] = comb[β_fx] = comb[β_fa] = comb[β_r1] = 0`, `comb[λ_CT] = 1 ≥ 0`
- **Exact Upper Bound:** **`γ ≤ 13/6 + 1 = 19/6 = 3.166667`** (`nonneg_ok = True`)!

### 2.2 Certificate B — Exact `16/5 = 3.200000` Ceiling WITH Paul's Rule `N6` (`QD-2-TIGHT`)
| Dual Weight `y_i` | Tight Constraint | Selected Move |
|---:|---|---|
| `2/5` | `P2b_d11_dy2_r11_ry0[0]` | `aff_ext(G1=0)` |
| `1/5` | `P3a_cycle4_EXT_I1_FX_r0[1]` *(WITH `N6`!)* | `quad(wb1<-M1^0,B1=0)` |
| `1/5` | `P3a_cycle4_EXT_I1_R_r0[0]` | `const(x1=0)` |
| `1/5` | `P4AND_NL_XOR_NL_AND_OPP_r001_bo2[0]` | `const(y=0)` |

- **Exact Conic Sum:** `comb[γ] = 1`, `comb[w_and] = -2`, `comb[w_xor] = -6/5`, `comb[α_I] = comb[α_R] = comb[β_fx] = comb[β_fa] = comb[β_r1] = 0`, `comb[λ_CT] = 3/2 ≥ 0`
- **Exact Upper Bound:** **`γ ≤ 2 + 6/5 = 16/5 = 3.200000`** (`nonneg_ok = True`)!

### 2.3 Certificate C — Exact `16/5 = 3.200000` ZERO-SHORTCUT Explicit Depth-3 Ceiling (`QD-2-EXPLICIT`, `use_n6_savings=False`)
| Dual Weight `y_i` | Tight Constraint (ALL `C_1, C_2` EXPLICIT!) | Selected Move |
|---:|---|---|
| `2/5` | `P3a_double_EXT_I1_R_EXT_NL_GATE_r00[0]` | `const(x=0)` |
| `1/5` | `P3a_cycle4_EXT_NL_GATE_r1[0]` | `const(x1=0)` |
| `1/5` | `P4BC_NL_AND_OPP_NL_AND_OPP_r111_bout3[0]` | `const(x=0)` |
| `1/5` | `SYS_D3_XOR_r000_XOR_XOR_EXT_I1_FA_EXT_I1_R[0]` | `quad(z<-M^0,B=0)` |

- **Exact Conic Sum:** `comb[γ] = 1`, `comb[w_and] = -9/5`, `comb[w_xor] = -7/5`, `comb[α_I] = comb[α_R] = comb[β_fx] = comb[β_fa] = comb[β_r1] = 0`, `comb[λ_CT] = 1/2 ≥ 0`
- **Exact Upper Bound:** **`γ ≤ 9/5 + 7/5 = 16/5 = 3.200000`** (`nonneg_ok = True`)!

---

## 3. Complete Verified Case-Tree Rules (`5Φ = 5|C| + 9i + |R(Q)| - |I_1^{free}|`, `Δ(5Φ) ≥ 25`)

Every non-constant `N1–N6`-normalized `B_2` circuit `(C, Q)` satisfies **at least one** of Priority Cases `P0–P4` on a topologically minimal `AND`-type gate `M` (inputs in the linear prefix). In **every single branch**, one `ΔS = 1` move drops `Ψ = 5|C| + 9i + |R(Q) ∩ Act(C)| - |I_1^{free}|` by **at least `25`**:

| Priority | Structural Case on Minimal `AND`-Gate `M` | Winning 1-Variable Move (`ΔS = 1`) | Worst-Case `ΔΨ` (Need `≥ 25`) |
|---|---|---|---|
| **P0** | Zero `AND`-gates (pure linear output `ℓ(X) ⊕ c`) | `aff(out := 0)` | Circuit becomes constant in `1` step (terminates!). |
| **P1a** | `M = x ∧ y`, `deg(x) = 1, deg(y) = 1`, `B = M ⊕ w_b` | `const(x := ctrl(M))` | `M, B` die (`+10`), BOTH `x, y` die (`+18`), lose at most `x, y, w_b` (`-3`) → **`25 ≥ 25`**! (Tightest `α_I = 9/5` case!) |
| **P1b** | `M = x ∧ y`, `deg(x) = 1, deg(y) ≥ 2` | `const(y := ctrl(M))` | `M, G_y, B` die (`+15`), BOTH `y, x` die (`+18`), lose at most `x, w_b` (`-2`) → **`31 ≥ 25`**! |
| **P1c** | `M = x ∧ G_1`, `deg(x) = 1`, `G_1` linear-prefix `XOR` | `aff(G_1 := ctrl(M))` | `G_1, M, B` + ext (`≥ +15` or `+20`), `x_p` & `x` BOTH die (`+18`), lose `≤ 3` → **`≥ 30 ≥ 25`**! |
| **P2a** | `M = G_1 ∧ G_2` (both linear-prefix `XOR` gates, incl. `supp ⊆ R(Q)`!) | `aff(G_j := ctrl(M))` on higher-outdeg `G_j` | If `d_1 = d_2 = 1`: `G_1, M, G_2(dead), B` (`+20`) + `i` (`+9`) - `w_b` (`-1`) = **`28 ≥ 25`**. If `d_j ≥ 2`: `G_j`, ext, `M, B` (`≥ +20`) + `9 - 2` = **`27 ≥ 25`**! |
| **P2b** | `M = G_1 ∧ y` (`G_1` linear `XOR`, `deg(y) ≥ 2`) | `const(y := ctrl)` if `d_1 = 1` else `aff(G_1 := ctrl)` | `d_1 = 1`: `M, G_y, G_1(dead), B` (`+20`) + `9 - 1` = **`28`**. `d_1 ≥ 2`: `G_1`, ext, `M, B` (`+20`) + `9 - 2` = **`27 ≥ 25`**! |
| **P2c** | `M = x ∧ y`, `deg(x) ≥ 3` | `const(x := ctrl(M))` | `M, G_{x1}, G_{x2}, B` (`≥ +20`) + `9 - 1` = **`28 ≥ 25`**! |
| **P2d** | `M = x ∧ y`, `deg(x) = deg(y) = 2`, `outdeg(M) ≥ 2` | `const(x := ctrl(M))` | `M, G_x, B_1, B_2` (`≥ +20`) + `9 - 2` = **`27 ≥ 25`**! |
| **P3a** | Shared troubled gates (`M_1, M_2` share `x`, 4-cycle, or double-`xy`) | `const` or `quad(z ← M_1 ⊕ c)` | Same-ctrl `const(x=ctrl)` kills `≥ 5` gates; opp-ctrl 4-cycle with `r=0, w_b ∈ I_1^{fx}` uses `quad` (`+20 + 9 - 2 - 2 = 25`), else `const` (`+15 + 9 + 1 = 25`)! |
| **P3b** | Troubled `M = x ∧ y` with linear side gate `G_x = x ⊕ z` | `const(y := ctrl)` (triggers `N4` on `G_x`!) or `const(x := ctrl)` / `quad` | If `x ∉ R(Q)`: `const(y=0)` kills `M, G_y, B` + `N4` deletes `G_x` (`+20 + 9 - 1 = 28`). If `x ∈ R(Q)`: `const(x=0)` gives `+15 + 9 + 1 = 25` (or `quad` / `const(z_b = ctrl)` if `B` is `I_1^{free}`!). |
| **P3c/d** | Same-ctrl `G_x` (`AND`) or ctrl-matching `B = M ∧ w_b` | `const(x := ctrl(M))` | Extra cascade gate killed (`≥ 4` gates → `≥ 27 ≥ 25`)! |
| **P4A** | Residual isolated troubled `M = x ∧ y`, `B = op(M, w_b)` (`w_b ∉ I_1^{free}`, e.g. nonlinear gate or `deg ≥ 2` input) | `const(x := ctrl(M))` (prefer `x ∈ R(Q)` if any!) | `M, G_x, B` (`+15`) + `i` (`+9`) + either `x ∈ R(Q)` (`+1`) OR `y ∉ R(Q)` enters `I_1^{free}` (`+1`) → **`25 ≥ 25`**! |
| **P4B-1** | Residual `B = M ⊕ z` (`z ∈ I_1^{free}`), `outdeg(B) = 1` | `const(x := ctrl(M))` | `M, G_x, B` (`+15`) + `9` + (`x ∈ R(Q)` or `y → I_1^{free}`, `+1`); `z` **stays `deg = 1` (`ΔI_1^{free} = 0`)** → **`25 ≥ 25`**! |
| **P4B-2** | Residual `B = M ⊕ z` (`z ∈ I_1^{free}`), `outdeg(B) ≥ 2` | **`quad(z ← M ⊕ c)`** *(picking `c = ctrl(C_j)` if any `C_j` is `AND`!)* | **Paul's `N6` Payoff!** Either some `C_j` is `AND` (`≥ 5` gates → `≥ 29`), or `outdeg(B) ≥ 3` (`≥ 5` gates → `≥ 28`), or `outdeg(B) = 2` both `XOR` and by **`N6`** at most 1 consumer loses `I_1^{free}`: `4` gates (`+20`) + `i` (`+9`) - `r_Q` (`≤ -2`) - `z` (`-1`) - `1` consumer (`-1`) = **`25 ≥ 25`**! |
| **P4C** | Residual `B = M ⊕ z` with **`z ∈ I_1^R`** (`z ∈ R(Q)`, `quad` blocked!) | `const(x := ctrl(M))` | `M, G_x, B` (`+15`) + `9` + (`x ∈ R(Q)` or `y → I_1^{free}`, `+1`); **`z ∈ I_1^R` has weight `0`!** → **`25 ≥ 25`**! |
| **P4-AND** | Residual `B = (¬M) ∧ z` (non-ctrl `AND`, `z ∈ I_1^{free}`) | `const(x := ctrl)` if `outdeg(B) = 1`; **`const(z := ctrl(B))`** if `outdeg(B) ≥ 2` | `outdeg(B) = 1`: `z` stays `deg = 1` → **`25`**. `outdeg(B) ≥ 2`: `B, M` + `2` ext (`+20`) + `9` - `z` (`-1`) - `2` ext (`-2`) = **`26 ≥ 25`**! |

---

## 4. Exact Witness & Obstruction Gadget Diagrams

### 4.1 The Tightest Breakthrough Gadget (`P4B-2` / `SYS_D3_XOR_r000_XOR_XOR_EXT_I1_FX_EXT_I1_R`)
```text
    x (deg 2, ~R(Q))     y (deg 2, ~R(Q))
      /        \          /        \
     v          v        v          v
  Gx = x⊕wx    M = x ∧ y          Gy = y⊕wy
                  |
                  v  (outdeg(M) = 1)
               B = M ⊕ z    <--- z (deg 1, I1_free, ~R(Q))
              /         \
             v           v
      C1 = B ⊕ u1     C2 = B ⊕ u2
      (u1 ∈ I1_free)  (u2 ∈ I1_R [or NL gate]; CANNOT both be I1_free by Paul's N6!)
```
- **Why `N6` forbids `u_1, u_2` both `I_1^{free}`:** Invertible linear bijection `u_1' := u_1 ⊕ z, u_2' := u_2 ⊕ z` rewrites `C_1 = M ⊕ u_1', C_2 = M ⊕ u_2'`, deleting `B` (`+5`) and killing `z` (`+9 - 1`) for `ΔΨ = +13 > 0` at `ΔS = 0`!
- **Why `β_r1 = 0` is forced (caught by Co-Ev Round 1!):** When `u_1 ∈ I_1^{free}` and `u_2 ∈ I_1^R`, `N6` cannot touch `u_2 ∈ R(Q)`, so `quad(z ← M ⊕ 0)` yields `ΔΨ = 5·4 + 9·1 - 2 - 1(z) - 1(u_1) - 0(u_2) = 25` (`3.20`) ONLY when `β_r1 = 0`!

### 4.2 The Sharp Affine-Disperser `rdq` Obstruction Gadget (`P2a_ALL_RQ_arity3` & `P2b_d12_dy2_r11_ry0`)
```text
  x1 ∈ R(Q)   x2 ∈ R(Q)   x3 ∈ R(Q)   (each outdeg = 2, feeding external XORs)
      \        /              |
       v      v               |
     L1 = x1 ⊕ x2             |
            \                /
             v              v
           L2 = L1 ⊕ x3   (all supp(L2) ⊆ R(Q), arity k = 3!)
                 |
                 v
           M = L2 ∧ y     (y ∉ R(Q), deg(y) = 2, Gy = y ⊕ wy)
                 |
                 v
           B = M ⊕ wb     (wb ∈ I1_free, outdeg(B) = 2)
```
- **On Quadratic Dispersers (`|R(Q)|`):** `aff(L_2 := 0)` eliminates `x_3 ← x_1 ⊕ x_2`, keeping every equation in `Q` degree `≤ 2`, adding `0` new variables to `R(Q)`, and **dropping `|R(Q)|` by `1`** (`ΔΨ ≥ 27 ≥ 25`)!
- **On Strict Local `rdq` Affine Dispersers (`AFF-2`):** Substituting `x_3 ← x_1 ⊕ x_2` into `Q` breaks read-once linearizability (`max dim` drops to `O(log n)`). Forbidding `aff(L_2 := 0)` leaves ONLY `const(y = 0)` (`3 - β_free`) or peeling `x_1, x_2, x_3` (`(2k + 2 + k α_R - β)/k → 2 + α_R < 3`), forcing `β_free = 0` and collapsing `γ` straight from `22/7` down to **`3.000000`**!

---

## 5. Independent Pure-Stdlib `fractions.Fraction` Verification Log

Executed on **Google Colab T4** (session `run-7cb620`, cleanly released on exit) via [`verify_exact_cert.py`](colab-b2-31n/verify_exact_cert.py) with `sys.modules["numpy"] = None` and `sys.modules["scipy"] = None` (100% pure Python stdlib, zero floating-point tolerance):

| Verification Suite | Potential `(α_I, α_R, β_free, β_r1)` | Cases | Exact `γ` | Tight Cases | Moves `(const / aff / quad / rew / 2var)` | Time | Verdict |
|---|---|---:|---:|---:|---|---:|:---:|
| **1. Hardened Case Tree (`P1–P4`, 1-var)** | `(2, 1/5, 1/5, 0)` | 493 | `16/5` | 118 | `411 / 33 / 49 / 0 / 0` | `1.39s` | **PASS** |
| **2. Massive N1–N6 Attacker Pool (`check_normalized=True`)** | `(2, 1/5, 1/5, 0)` | 3,200 | `16/5` | 420 | `2787 / 10 / 390 / 13 / 0` | `7.87s` | **PASS** |
| **3. ZERO-SHORTCUT Explicit Suite (`use_n6_savings=False`, 1-var)** | `(2, 1/5, 1/5, 0)` | 958 | `16/5` | 289 | `700 / 9 / 249 / 0 / 0` | `1.66s` | **PASS** |
| **4a. Minimal-`α_I` (`3.20n - 5d`) Hardened Case Tree** | **`(9/5, 1/5, 1/5, 0)`** | 493 | **`16/5`** | 118 | `411 / 33 / 49 / 0 / 0` | `0.77s` | **PASS** |
| **4b. Minimal-`α_I` (`3.20n - 5d`) Massive Attacker Pool** | **`(9/5, 1/5, 1/5, 0)`** | 3,200 | **`16/5`** | 420 | `2787 / 10 / 390 / 13 / 0` | `7.33s` | **PASS** |
| **4c. Minimal-`α_I` (`3.20n - 5d`) ZERO-SHORTCUT Explicit Suite** | **`(9/5, 1/5, 1/5, 0)`** | 958 | **`16/5`** | 289 | `700 / 9 / 249 / 0 / 0` | `2.13s` | **PASS** |
| **5a–5c. All 3 Exact Rational LP Dual Upper Bounds** | `QD-1` (`19/6`), `QD-2-TIGHT` (`16/5`), `QD-2-EXPLICIT` (`16/5`) | 3 certs (`4` terms each) | `19/6`, `16/5`, `16/5` | — | `nonneg_ok = True` | `< 0.01s` | **PASS** |

- **Overall Result:** `OVERALL VERIFICATION: PASS 100% (ZERO ERRORS) | min_verified_gamma = 16/5 (3.200000)`!
  *(Note: `QD-2-EXPLICIT` in `colab_rq_diamond_search.py` verifies `963` explicit cases = these `958` cases plus `5` explicit `EXP_cycle4_*` expansions; all `963/963` pass at `16/5 = 3.200000` with `use_n6_savings = False`!)*

---

## 6. Wave 28/29 Lean 4 Formalization Blueprint (`RhoFloor/QuadDisperserGateElimFloor.lean`)

Designed to import [`RhoFloor/FullBasisGateElimFloor.lean`](../RhoFloor/FullBasisGateElimFloor.lean) directly and reuse `B2Op`, `B2Wire`, `B2Gate`, `B2Program`, `B2Circuit`, `b2SimplifyGate`, and `b2_exists_deleteDeadGate`.

```lean
import RhoFloor.FullBasisGateElimFloor

namespace RhoFloor.QuadDisperserGateElimFloor

open RhoFloor.FullBasisGateElimFloor

/-- A degree-≤ 2 Boolean polynomial over `𝔽_2^n`, represented as a constant plus
a linear support `lin : Finset (Fin n)` plus a set of quadratic monomials `quad : Finset (Fin n × Fin n)`. -/
structure QuadPoly (n : ℕ) where
  const : Bool
  lin   : Finset (Fin n)
  quad  : Finset (Fin n × Fin n)

def QuadPoly.eval {n : ℕ} (p : QuadPoly n) (x : Fin n → Bool) : Bool :=
  p.const ^^ (p.lin.fold xor false x) ^^ (p.quad.fold xor false fun uv => x uv.1 && x uv.2)

/-- **`(n, s, 2^d)`-Quadratic Disperser:** `f : (Fin n → Bool) → Bool` is non-constant on EVERY
variety `{x | ∀ j, (qs j).eval x = false}` cut out by `≤ s` quadratic polynomials of cardinality `≥ 2^d`. -/
def IsQuadraticDisperser {n : ℕ} (f : (Fin n → Bool) → Bool) (s d : ℕ) : Prop :=
  ∀ (m : ℕ) (hm : m ≤ s) (qs : Fin m → QuadPoly n),
    let V : Finset (Fin n → Bool) := Finset.univ.filter fun x => ∀ j, (qs j).eval x = false
    2 ^ d ≤ V.card → ∃ x ∈ V, ∃ y ∈ V, f x ≠ f y

/-- **Wave 28 Counting Existence (`exists_quadDisperser_of_budget`):**
Analogous to `exists_affineDisperser_of_budget`, whenever `s * (n^2 + n + 1) + 1 < 2 ^ d`
(e.g. `s = n, d = ⌈3 log₂ n⌉ + 2`), there exists an `(n, s, 2^d)`-quadratic disperser `f`. -/
theorem exists_quadDisperser_of_budget {n s d : ℕ}
    (hbudget : s * (n * n + n + 1) + 1 < 2 ^ d) :
    ∃ f : (Fin n → Bool) → Bool, IsQuadraticDisperser f s d := by
  sorry -- Wave 28: union bound over ≤ 2^(s * (C(n,2) + n + 1)) varieties, each having ≤ 2 constant functions

/-- Triangular sequence of `S` degree-≤ 2 substitutions `z_t = p_t(X_rem)`, explicitly carrying
the RHS-variable set `R(Q) ⊆ Fin n` and maintaining exact variety cardinality `2^(n - S)`. -/
structure TriangularQuadSystem (n : ℕ) where
  steps   : ℕ
  elimSet : Finset (Fin n)
  rhsSet  : Finset (Fin n)
  eqs     : Fin steps → QuadPoly n
  hcard   : elimSet.card = steps
  hdisj   : Disjoint elimSet rhsSet
  hvar    : (Finset.univ.filter fun x : Fin n → Bool => ∀ j, (eqs j).eval x = false).card = 2 ^ (n - steps)

/-- Full-`B_2` circuit with a uniquely-solvable `XOR` linear prefix + acyclic nonlinear suffix
(strictly generalizes `B2Circuit n 1` via `B2Circuit.toLinPrefix` with identical `size`). -/
structure LinPrefixB2Circuit (n : ℕ) where
  linSize : ℕ
  nlSize  : ℕ
  -- Uniquely-solvable linear system on `linSize` XOR gates + acyclic `B2Program (n + linSize) nlSize`
  -- Total gate count: `size := linSize + nlSize`

/-- **Integer-Scaled Master Potential (`5Φ` — zero fractions, pure `ℤ`/`ℕ` `omega`!):**
`Ψ(C, Q) = 5 * C.size + 9 * i_active(C) + |R(Q) ∩ Act(C)| - |I_1^{free}(C, Q)|`. -/
def quadPotential {n : ℕ} (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n) : ℤ :=
  5 * (C.linSize + C.nlSize : ℤ)
  + 9 * (activeInputs C).card
  + ((Q.rhsSet ∩ activeInputs C).card : ℤ)
  - ((freeDeg1Inputs C Q).card : ℤ)

/-- **Wave 28 Key Normalization Lemma (`n6_fanout_xor_diamond_erasure` — Paul's Rule `N6`):**
If `z ∈ I_1^{free}(C, Q)` feeds `B = w ⊕ z` whose every consumer `C_j` (`j = 1..k`) is an `XOR`-gate
reading a distinct `u_j ∈ I_1^{free}(C, Q) \ {z}`, then the invertible `𝔽_2`-linear bijection
`u_j' := u_j ⊕ z` deletes `B`, kills `z`, leaves `Q` unchanged (up to invertible linear basis change),
strictly decreases `C.size` by `1`, and drops `quadPotential` by `≥ 13`. -/
theorem n6_fanout_xor_diamond_erasure {n : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n)
    /- N6 diamond hypothesis -/ :
    ∃ C' : LinPrefixB2Circuit n,
      C'.linSize + C'.nlSize + 1 = C.linSize + C.nlSize ∧
      quadPotential C' Q + 13 ≤ quadPotential C Q := by
  sorry -- Wave 28 (~90 LOC)

/-- **Wave 29 Single-Step Elimination Lemma (`quad_elim_step_ge_25`):**
On any non-constant `N1–N6`-normalized `(C, Q)`, one 1-variable substitution (`const`, `aff` via
linear-prefix path reversal, or `quad` on `z ∉ R(Q)`) advances `Q.steps` by `1` and drops
`quadPotential` by at least `25`. -/
theorem quad_elim_step_ge_25 {n : ℕ}
    (C : LinPrefixB2Circuit n) (Q : TriangularQuadSystem n)
    (hnorm : IsNormalizedN1N6 C Q) (hnonconst : ¬ IsConstOnVariety C Q) :
    ∃ (C' : LinPrefixB2Circuit n) (Q' : TriangularQuadSystem n),
      Q'.steps = Q.steps + 1 ∧
      quadPotential C' Q' + 25 ≤ quadPotential C Q := by
  sorry -- Wave 29: P1-P4 case split (~320 LOC, pure integer `omega`!)

/-- **Wave 29 Headline Theorem (`quadDisperser_b2_size_ge_3_2n`):**
For EVERY `d ≤ n`, EVERY `(n, n, 2^d)`-quadratic disperser `f : (Fin n → Bool) → Bool`,
EVERY polarity `b : Bool`, and EVERY standard acyclic full-`B_2` circuit `C : B2Circuit n 1`
computing `x ↦ xor b (f x)`:
  **`16 * n ≤ 5 * C.size + 25 * d`**  (i.e. **`C.size ≥ 3.20 * n - 5 * d`**)! -/
theorem quadDisperser_b2_size_ge_3_2n {n d : ℕ} (hdn : d ≤ n)
    {f : (Fin n → Bool) → Bool} (hf : IsQuadraticDisperser f n d)
    (b : Bool) (C : B2Circuit n 1)
    (hcomp : ∀ x : Fin n → Bool, C.eval x 0 = xor b (f x)) :
    16 * n ≤ 5 * C.size + 25 * d := by
  sorry -- Wave 29: 20-line telescoping induction using `quad_elim_step_ge_25` + `hf`
        -- Initial: Ψ(C_0, ∅) ≤ 5 * C.size + 9 * n; Terminal: Ψ(C_T, Q_T) ≥ 0 and T > n - d
        -- => 5 * C.size + 9 * n ≥ 25 * (n - d) => 16 * n ≤ 5 * C.size + 25 * d!

end RhoFloor.QuadDisperserGateElimFloor
```
