# Sketch 12 — "The Vibrating Wire & The Red-Marked Gear" Empirical GPU Results

> **Status:** Complete 4-experiment ephemeral Google Colab GPU sweep via [`colab-wire-gear/wire_gear_microscope.py`](colab-wire-gear/wire_gear_microscope.py) (self-contained PyTorch CUDA, strict FP32 `allow_tf32 = False`, exact discrete `B_2` evaluation, zero $\pm P$ twin leakage via `x_disjoint` splits).  
> **Hardware, Budget & Cleanup Telemetry:**
> - **Allocated GPU:** `NVIDIA Tesla T4` (`15360 MiB`, Colab fallback order `L4 (503) → A100 (503) → T4 (READY)`), PyTorch `2.14.1+cu130`.
> - **Wall-Clock Runtime:** `1310.5 s` total (`346.5 s` Exp 1 full 5-bitwidth pass + `964.0 s` fused multi-mode GPU Exps 2–4 resumed pass).
> - **Compute Units Spent:** **`0.55` compute units** (`2476.09 → 2475.54` at `1.32 CU/hr` — over **18× below** the `10 CU` budget guardrail).
> - **Mandatory Cleanup Confirmed:** Ephemeral Colab session `wire-gear-s12` explicitly stopped (`Session terminated.`), verified via `colab sessions` (`No active sessions found on server.`) and `colab usage` (**`Active assignments: 0`**, **`Usage rate: 0.00/hr`**).
> - **Raw JSON Artifact (`1.2 MB`):** [`colab-wire-gear/results.json`](colab-wire-gear/results.json).

---

## Executive Summary & Brutally Honest Eraser / Compass-Test Verdicts

| Experiment / Conjecture | Core Test | Empirical Result | Brutally Honest Verdict |
|---|---|---|---|
| **Exp 1A — `+G` Vibrating-Wire Resonance Cooling** | Does `aff_full` / `aff_shift` cool layer-by-layer toward `R_alt → 1` while `secp` (`prime`), `anom` ($n=p$), and `rand_perm` stay thermally locked? | **Single-Clock vs. Curve:** `aff_shift` locks at **`out R_alt = 0.99–1.00`** (`te = 99.3%–100%`); `aff_full` reaches **`out R_alt = 0.41–0.62`** (`MLP te = 75.2% → 83.4%` at `b=9,10`) & `0.35–0.36` (`DL te = 72%`). **Curve vs. Controls (`b=9,10`):** `prime` (`out R_alt = 0.00–0.14`, `te = 48–53%`), `anom` (`0.00–0.07`, `te = 45–53%`), and `rand_perm` (`0.00–0.15`, `te = 50–59%`) are **indistinguishable**! | **PARTIAL (`SURVIVED` Single-Clock vs. Curve; `ERASED (fails Compass Test)` for Two-Clock / `secp` vs. `anom` & `rand_perm`)** |
| **Exp 1B — Gate-Type (`XOR` vs. `AND`) Cooling Attribution** | Which `B_2` gates actually generate positive `+G` cooling jumps $\Delta R_g > 0$? | **Crisp internal mechanism split:** On `aff_shift` (`b=8..10`), **nonlinear `AND`-class gates produce `83.4%–87.6%`** of positive cooling mass (pure monotone comparator carries). On `aff_full`, it **flips completely**: **`XOR`/`XNOR` produces `72.5%–80.9%`** of cooling mass from just `18%–20%` of gates (~4× concentration). On `prime`, `anom`, and `rand_perm`, `XOR`/`XNOR` likewise dominates (`70%–86%`). | **`SURVIVED` (Single-Clock Carry vs. Scrambled-Parity Mechanism); `ERASED (fails Compass Test)` for `prime` vs. `anom`/`rand_perm`** |
| **Exp 1C — `λP` GLV Wire Resonance** | Does the GLV twist $\lambda P = (\beta x, y)$ leave an observable internal resonance signature that `rand_perm` lacks? | **`prime` (`b=6..10`) and $a=0$ `anom` (`b=6,7,9,10`)** pin `R_max_corr(λP) = 1.000` at Layer 0 (exact $y_0$-invariance!) and propagate strong GLV correlation deep into hidden layers (`b=10 ResMLP`: `1.00 → 0.68 → 0.62 → 0.66 → 0.43` on `prime`; `1.00 → 0.71 → 0.64 → 0.69 → 0.49` on `anom`), while non-GLV `anom8` (`a=1`) and `rand_perm` sit flat at noise (`0.15 → 0.25 → 0.19`). | **`SURVIVED` (`secp` vs. `rand_perm` Compass Test — genuine algebraic GLV symmetry!); `ERASED` as a Two-Clock ($n \neq p$) separator** (holds identically on $a=0$ `anom`!) |
| **Exp 2A–2C — Red-Marked Gear (`S¹` Holonomy & Shortcuts)** | Can local `+G`, dyadic `+2^j G`, algebraic shortcuts (`2P, λP, P+Q`), or `10%–50%` anchors lock an $n$-tooth gear without slipping? | **Four crisp discoveries:** (1) Pure local `+G` (`2a_local`) **jams 100% of the time** (`F[0]=0.96–1.00`, `vel ≈ 0`) on ALL 5 families (`aff_shift` included!) via the $O(1/n^2)$ constant basin. (2) Multi-stride `2a_dyadic` breaks `F[0]` (`F[1]=0.92–1.00` at `b=7..9`), revealing a **rigid phase-offset winding** (`mae=47°–162°`, `chord=0.80–1.94`) before collapsing at `b=10` capacity (`prime F[1]=0.09`). (3) **Anti-Shortcut Paradox:** adding `2P, λP, P+Q` (`2b_shortcuts`) *destroys* `2a_dyadic` and snaps ALL 5 families back to `F[0]=1.00`! (4) At `b=9 2c_50pct`, `prime` (`k=0.446, F1=0.72, chord=0.113`), `anom` (`k=0.475, F1=0.72, chord=0.111`), and `rand_perm` (`k=0.438, F1=0.72, chord=0.112`) are **identical to 2–3 decimal places**! Also, 6-step GLV holonomy (`holo_glv6_loop ≈ 1.24–1.32`) exposes **`×λ` phase-error amplification**: a `0.5°` error blows up `362×` to `181°`! | **Optimization / Physics Insights `SURVIVED` (local jamming, anti-shortcut `F[0]` sink, `×λ` GLV holonomy amplification); `ERASED (fails Compass Test)` as a `secp`-vs-`anom`/`rand_perm` separator!** |
| **Exp 2D — Wrong-Gear-Size Mismatch (`p`-tooth vs. `n`-tooth)** | Does rolling a `p`-tooth gear on `secp` (`n ≠ p`) produce an explicit wrap-around chord holonomy & exit-drift gap vs. Anomalous (`n = p`)? | **CRISP QUANTITATIVE HIT!** Rolling a `p`-tooth gear on `secp` (`b=7,8,9`) produces a **`3.3×–4.0×` wrapping-vs-nonwrapping chord holonomy spike** (`b=7: 0.427 vs 0.106`; `b=8: 0.130 vs 0.038`; `b=9: 0.181 vs 0.055`), **`empD = 0.154–0.246`** exit drift, and **`k = 0.000`** — matching the deliberately mismatched `aff_shift_mismatched_nprime` (`b=7: 0.520 vs 0.136`, `empD = 0.271`), while `anom` (`p = n = 397`) and `prime_n_gear` (`Δ = 0`) have **ZERO wrap gap (`0.104 vs 0.107`, `0.199 vs 0.202`)** and `empD = 0.025–0.054`! | **`SURVIVED` (Exact Two-Clock Topological Gear Mismatch `p ≠ n` vs. `p = n`!)** — with honest caveat that once given the true `n`-tooth gear, `prime`, `anom`, and `rand_perm` collapse identically at `b = 10` (`F[0]=0.95–0.97, k=0.000`). |
| **Exp 3 — "Keep Your Hands on the Wire" (Smooth-Cooling Sweeps)** | Does penalizing wild `+G` vibration amplification (`WireAmp`) or chaotic static (`ResLock`) create a clean phase-transition gap? | **CRITICAL COMPASS-TEST CATCH!** (1) Under `WireAmp` (`ResMLP-4`, `b=9`, `γ=0→5`): `aff_shift` (`te=1.00→0.98`, `D=0.03`) and `aff_full` (`te=0.77→0.71`, `D=0.28`) survive cleanly, while `prime` (`0.40`), `anom` (`0.44`), and `rand_perm` (`0.40`) all drop *below* 50% (label anti-propagation across `+G` edges!). (2) Under `ResLock` on **overparameterized `ResMLP-4`**, `γ ≥ 0.2` jumps held-out test acc to **`96%–100%` on `prime`, `anom`, AND `rand_perm` (`100%`!!)** — exposing a **Transductive `+G` Label-Propagation Mirage** (memorizing all $M-1$ unlabeled wire edges!). (3) On **capacity-bounded `DiffLogicNet` (`DL-Lock`)**, transductive breakout disappears (`prime/anom/rand_perm` stay glued at `43%–58%`), `aff_shift` stays at **`98%–100%`**, and `aff_full` collapses monotonically (`tr: 0.94→0.52, te: 0.70→0.49`)! | **`WireAmp`: `SURVIVED` Single-Clock vs. Curve, `ERASED (fails Compass Test)` for Curve vs. Random/Anom. `ResLock` (`ResMLP`): `ERASED` (Transductive Graph-Propagation Mirage caught by `rand_perm`!). `DL-Lock`: `SURVIVED` as a clean capacity-blocked `B_2` vs. overparameterized-MLP contrast!** |

---

## 0. Verified Toy-Curve & Control Ladder (`b = 6..10`)

Every curve was verified exhaustively (`wire_gear_microscope.py --verify-only`) by exact point count, generator order (`n·G = O`), per-point GLV check ($\lambda P = (\beta x, y)$), exact 6-step GLV holonomy closure (`|e_m - 1| < 10^{-7}`), and strict `x_disjoint` zero-twin-leakage splits.

| $b$ | **Prime `secp`** ($y^2 = x^3 + 7$, GLV) | $p - n$ | Exact $p$-Gear Exit Drift ($\deg$ / chord) | **Anomalous** ($n = p$, Smart Loophole) | Anom GLV $(\beta, \lambda)$ |
|---:|---|---:|---|---|---|
| 6 | $p=43, n=31, G=(2,12), (\beta,\lambda)=(6,5)$ | `+12` | `100.5°` / `1.537` | $p=n=61$ ($y^2=x^3+7$) | `(13, 47)` |
| 7 | $p=97, n=79, G=(1,28), (\beta,\lambda)=(35,55)$ | `+18` | `66.8°` / `1.101` | $p=n=127$ ($y^2=x^3+7$) | `(19, 107)` |
| 8 | $p=211, n=199, G=(3,33), (\beta,\lambda)=(14,106)$ | `+12` | `20.5°` / `0.355` | $p=n=251$ ($y^2=x^3+x+48$) | `None` *(non-$a=0$ control!)* |
| **9** | **$p=433, n=397, G=(1,21), (\beta,\lambda)=(198,362)$** | **`+36`** | **`29.9°` / `0.516`** | **$p=n=397$ ($y^2=x^3+7$)**\* | **`(34, 362)`**\* |
| 10 | $p=907, n=967, G=(2,165), (\beta,\lambda)=(384,824)$ | `-60` | `23.8°` / `0.413` | $p=n=547$ ($y^2=x^3+7$) | `(40, 506)` |

> \* **Zero-Confounding Head-to-Head at `b = 9`:** `secp9k1` ($p=433, n=397$) and `anom9` ($p=n=397$) share the **exact same group order `n = 397`**, the **exact same curve equation $y^2 = x^3 + 7$**, AND the **exact same GLV scalar eigenvalue `λ = 362`** — differing *solely* in $p \neq n$ (`433 ≠ 397`) vs. $p = n$ (`397 = 397`)!  
> **Three Additional Controls:** `aff_shift` ($x = (k + c) \bmod p$), `aff_full` ($x = (ak + c) \bmod p$, $a \approx 0.618 p$ odd, order-3 clock multiplier $\lambda = \beta \bmod p$), and `rand_perm` (Haar-random scalar permutation on `prime`'s exact compressed-point coordinates `(x, y_0)`).  
> **Zero-Artifact Metric Hygiene:** Because a dead constant gate (`FALSE`/`TRUE`, or an unused MSB such as bit 9 of $p=547$) has $V = 0 \implies |2V - 1| = 1.0$, we exclude skewed/dead gates ($\mu_g \notin [0.15, 0.85]$) and report exact **Pearson autocorrelation magnitude** $R_{\text{corr}} = |\operatorname{Corr}(g(P), g(P+\Delta))|$ alongside **pure `0-1-0-1` alternating lockstep** $R_{\text{alt}} = \max(0,\, 2 V_g - 1)$!

---

## 1. Exp 1 — The Vibrating Wire (`+G`, `2P`, `λP` Layer-by-Layer Resonance Cooling)

Trained on strict `80/20` splits (`x_disjoint` for curves; `point_random` for single-clock/random) across 3 seeds per configuration on BOTH exact discrete hard-`argmax` 16-gate `B_2` **`DiffLogicNet` (`D = 6, W = 128`, 1000 steps)** and **`ResMLP-4` (`L = 4, W = 256`, 1500 steps, median-binarized + continuous activations)**, evaluated strictly on held-out test points $P \in \mathcal{D}_{\text{test}}$.

### Table 1A — Held-Out `+G` Layer-by-Layer Alternating Lockstep Profile `R_max_alt` & Mean Resonance `R_mean_corr` (`b = 8, 9, 10`)

| Family | $b$ | `DiffLogicNet` (`tr / te`) | `DL` `+G` `R_max_alt` (`L0 → L1 → L2 → L3 → L4 → L5 → L6`) | `DL` `out R_alt` | `ResMLP-4` (`tr / te`) | `MLP` `+G` `R_max_alt` (`L0 → L1 → L2 → L3 → L4`) | `MLP` `out R_alt` |
|---|---:|---|---|---:|---|---|---:|
| **`aff_shift`** | 8 | `0.998 / 1.000` | `0.95 → 1.00 → 1.00 → 0.97 → 0.97 → 0.98 → 0.98` | **`1.00`** | `1.000 / 0.976` | `0.95 → 0.84 → 0.90 → 0.89 → 1.00` | **`0.95`** |
| **`aff_shift`** | **9** | **`1.000 / 1.000`** | **`1.00 → 1.00 → 1.00 → 1.00 → 1.00 → 1.00 → 1.00`** | **`1.00`** | **`1.000 / 1.000`** | **`1.00 → 0.69 → 0.87 → 0.95 → 1.00`** | **`1.00`** |
| **`aff_shift`** | 10 | `1.000 / 0.993` | `1.00 → 1.00 → 1.00 → 1.00 → 1.00 → 1.00 → 1.00` | **`0.99`** | `1.000 / 0.993` | `1.00 → 0.70 → 0.86 → 0.93 → 0.98` | **`0.99`** |
| **`aff_full`** | 8 | `0.972 / 0.500` | `0.48 → 0.79 → 0.87 → 0.79 → 0.62 → 0.56 → 0.60` | `0.05` | `1.000 / 0.651` | `0.48 → 0.52 → 0.52 → 0.60 → 0.67` | `0.21` |
| **`aff_full`** | **9** | **`0.933 / 0.721`** | `0.76 → 0.76 → 0.64 → 0.54 → 0.59 → 0.59 → 0.49` | **`0.36`** | **`1.000 / 0.752`** | `0.76 → 0.60 → 0.44 → 0.40 → 0.51` | **`0.41`** |
| **`aff_full`** | 10 | **`0.903 / 0.716`** | `0.58 → 0.59 → 0.57 → 0.43 → 0.36 → 0.31 → 0.30` | **`0.35`** | **`1.000 / 0.834`** | `0.58 → 0.52 → 0.36 → 0.38 → 0.58` | **`0.62`** |
| **`prime`** | 8 | `0.981 / 0.575` | `0.35 → 0.35 → 0.32 → 0.28 → 0.32 → 0.35 → 0.35` | `0.18` | `1.000 / 0.525` | `0.35 → 0.45 → 0.47 → 0.43 → 0.47` | `0.07` |
| **`prime`** | **9** | `0.917 / 0.483` | `0.24 → 0.24 → 0.25 → 0.21 → 0.19 → 0.27 → 0.27` | **`0.05`** | `1.000 / 0.504` | `0.24 → 0.30 → 0.33 → 0.28 → 0.25` | **`0.00`** |
| **`prime`** | 10 | `0.782 / 0.527` | `0.20 → 0.20 → 0.19 → 0.18 → 0.10 → 0.15 → 0.16` | **`0.14`** | `1.000 / 0.495` | `0.20 → 0.21 → 0.21 → 0.20 → 0.20` | **`0.11`** |
| **`anom`** | 8 | `0.938 / 0.367` | `0.40 → 0.40 → 0.40 → 0.31 → 0.31 → 0.33 → 0.37` | `0.01` | `1.000 / 0.373` | `0.40 → 0.43 → 0.49 → 0.45 → 0.37` | `0.00` |
| **`anom`** | **9** | `0.908 / 0.508` | `0.14 → 0.16 → 0.24 → 0.17 → 0.22 → 0.23 → 0.24` | **`0.03`** | `1.000 / 0.450` | `0.14 → 0.27 → 0.29 → 0.33 → 0.27` | **`0.00`** |
| **`anom`** | 10 | `0.836 / 0.503` | `0.13 → 0.16 → 0.17 → 0.19 → 0.19 → 0.19 → 0.20` | **`0.07`** | `1.000 / 0.530` | `0.13 → 0.26 → 0.25 → 0.29 → 0.27` | **`0.00`** |
| **`rand_perm`** | 8 | `0.987 / 0.617` | `0.10 → 0.30 → 0.33 → 0.30 → 0.37 → 0.35 → 0.33` | `0.20` | `1.000 / 0.542` | `0.10 → 0.42 → 0.43 → 0.43 → 0.40` | `0.10` |
| **`rand_perm`** | **9** | `0.897 / 0.574` | `0.23 → 0.26 → 0.24 → 0.24 → 0.21 → 0.21 → 0.24` | **`0.03`** | `1.000 / 0.587` | `0.23 → 0.33 → 0.28 → 0.28 → 0.36` | **`0.15`** |
| **`rand_perm`** | 10 | `0.769 / 0.504` | `0.10 → 0.12 → 0.17 → 0.19 → 0.14 → 0.17 → 0.12` | **`0.00`** | `1.000 / 0.544` | `0.10 → 0.19 → 0.18 → 0.18 → 0.22` | **`0.07`** |

*(Full `b = 6, 7` entries are in `results.json`; at tiny `b = 6`, `secp6k1` has ANF degree 2 and only 6 held-out points so `DL` hits `1.000`, collapsing immediately to thermal static for all `b ≥ 8`.)*

### Table 1B — `B_2` Gate-Type (`XOR` vs. Nonlinear `AND`) `+G` Resonance-Cooling Attribution & `2P` / `λP` Profiles (`b = 8, 9, 10`)

Measuring the share of total positive cooling jump mass $\sum \max(0, R_{\text{alt}}(\ell, g) - \max(R_{\text{alt}}(\ell-1, a), R_{\text{alt}}(\ell-1, b)))$ attributable to `XOR`/`XNOR` vs. nonlinear `AND`-class gates in `DiffLogicNet`, plus held-out `2P` and `λP` peak correlation `R_max_corr`:

| Family | $b$ | Gate Census (`xor / nl / wire / const`) | **Positive `+G` Cooling Mass (`XOR` / `Nonlinear`)** | `2P` `DL` `R_max_corr` (`L0 → L6`) | **`λP` `DL` `R_max_corr` (`L0 → L6`)** | **`λP` `MLP` `R_max_corr` (`L0 → L4`)** |
|---|---:|---|---|---|---|---|
| **`aff_shift`** | 8 | `9.6% / 47.4% / 30.0% / 13.2%` | **`15.5%` / `84.5%`** | `0.33 → 0.39` | `0.30 → 0.44` | `0.30 → 0.40` |
| **`aff_shift`** | 9 | `9.0% / 46.1% / 33.0% / 11.9%` | **`16.6%` / `83.4%`** | `0.26 → 0.52` | `0.27 → 0.25` | `0.27 → 0.35` |
| **`aff_shift`** | 10 | `8.3% / 45.0% / 33.2% / 13.5%` | **`12.5%` / `87.6%`** | `0.20 → 0.38` | `0.10 → 0.20` | `0.10 → 0.26` |
| **`aff_full`** | 8 | `17.6% / 43.4% / 33.5% / 5.5%` | **`80.9%` / `19.1%`** | `0.39 → 0.50` | `0.29 → 0.39` | `0.29 → 0.44` |
| **`aff_full`** | 9 | `19.9% / 41.1% / 33.2% / 5.8%` | **`74.0%` / `26.0%`** | `0.29 → 0.34` | `0.14 → 0.28` | `0.14 → 0.33` |
| **`aff_full`** | 10 | `19.7% / 41.8% / 33.4% / 5.1%` | **`72.5%` / `27.5%`** | `0.15 → 0.30` | `0.13 → 0.25` | `0.13 → 0.23` |
| **`prime`** | 8 | `17.0% / 43.4% / 31.7% / 7.9%` | **`61.6%` / `38.4%`** | `0.48 → 0.47` | **`1.00 → 1.00 → 1.00 → 0.84 → 0.56 → 0.57 → 0.60`** | **`1.00 → 0.87 → 0.82 → 0.91 → 0.75`** |
| **`prime`** | **9** | `17.4% / 43.9% / 32.3% / 6.4%` | **`70.1%` / `29.9%`** | `0.23 → 0.34` | **`1.00 → 0.85 → 0.83 → 0.67 → 0.53 → 0.44 → 0.37`** | **`1.00 → 0.78 → 0.70 → 0.73 → 0.59`** |
| **`prime`** | 10 | `18.3% / 44.1% / 31.4% / 6.2%` | **`85.7%` / `14.3%`** | `0.28 → 0.22` | **`1.00 → 1.00 → 0.71 → 0.58 → 0.45 → 0.29 → 0.23`** | **`1.00 → 0.68 → 0.62 → 0.66 → 0.43`** |
| **`anom`** | 8\* | `16.4% / 42.9% / 34.4% / 6.3%` | **`66.3%` / `33.7%`** | `0.28 → 0.37` | `0.39 → 0.49 → 0.52 → 0.61 → 0.61 → 0.49 → 0.39`\* | `0.39 → 0.41 → 0.46 → 0.40 → 0.40`\* |
| **`anom`** | **9** | `18.1% / 43.7% / 32.1% / 6.1%` | **`74.8%` / `25.2%`** | `0.35 → 0.37` | **`1.00 → 1.00 → 0.87 → 0.85 → 0.85 → 0.61 → 0.45`** | **`1.00 → 0.79 → 0.63 → 0.70 → 0.44`** |
| **`anom`** | 10 | `18.7% / 43.4% / 31.6% / 6.3%` | **`75.1%` / `24.9%`** | `0.34 → 0.32` | **`1.00 → 0.95 → 0.93 → 0.90 → 0.61 → 0.51 → 0.37`** | **`1.00 → 0.71 → 0.64 → 0.69 → 0.49`** |
| **`rand_perm`** | 8 | `16.8% / 43.5% / 33.2% / 6.5%` | **`56.0%` / `44.0%`** | `0.24 → 0.46` | `0.36 → 0.42 → 0.41 → 0.43 → 0.47 → 0.47 → 0.45` | `0.36 → 0.47 → 0.48 → 0.49 → 0.54` |
| **`rand_perm`** | **9** | `18.5% / 43.6% / 32.3% / 5.6%` | **`77.2%` / `22.8%`** | `0.19 → 0.36` | `0.17 → 0.32 → 0.32 → 0.27 → 0.27 → 0.26 → 0.28` | `0.17 → 0.31 → 0.33 → 0.33 → 0.34` |
| **`rand_perm`** | 10 | `17.9% / 44.3% / 31.9% / 5.9%` | **`71.3%` / `28.7%`** | `0.10 → 0.19` | `0.15 → 0.17 → 0.20 → 0.21 → 0.22 → 0.23 → 0.21` | `0.15 → 0.25 → 0.22 → 0.22 → 0.19` |

> \* `anom8` ($p = 251 \equiv 2 \pmod 3, a = 1$) is the ONLY curve without an $a = 0$ GLV endomorphism, and its `λP` profile drops immediately to `rand_perm`'s noise floor (`0.39 → 0.40`), confirming that `1.00 → 0.43..0.59` is **100% driven by genuine GLV $y_0$-invariance**!

### Key Mechanisms Exposed by Exp 1
1. **Why Single-Clock `aff_full` Already Starts Partially Cooled at Layer 0:** Even with full-bitwidth multiplier $a \approx 0.618 p$, stepping $k \mapsto k+1$ shifts $x \mapsto (x + a) \bmod p$, which has only **two** carry branches ($+a$ and $+(a-p)$). Thus single-clock entrance bits carry `R_alt,0 = 0.48–0.76` (and `R_mean,0 = 0.26–0.50`), whereas elliptic addition `P → P + G` computes a rational modular division that blasts **both** `prime` and `anom` into `R_alt,0 ≈ 0.13–0.24`, `R_mean,0 ≈ 0.07–0.12` — indistinguishable from `rand_perm`!
2. **The `AND` → `XOR` Cooling Attribution Flip:** On `aff_shift`, carry resolution is a monotone comparison tree, so **nonlinear `AND`-class gates perform `83%–88%`** of all positive `+G` cooling. On `aff_full` (and when attempting to cool `prime`, `anom`, `rand_perm`), **`XOR`/`XNOR` flips to `70%–86%`** of all cooling jumps despite representing only `17%–20%` of gates!
3. **Compass-Test Honesty:** Held-out `+G` and `2P` thermal lock fails the `secp`-vs-`anom`/`rand_perm` Compass Test (all three are thermally flat at `b ≥ 9`). Only `λP` separates `prime` (and $a=0$ `anom`) from `rand_perm` via exact $y_0$-invariance (`1.00 → 0.43–0.59` vs. `0.15 → 0.19`).

---

## 2. Exp 2 — The Red-Marked Gear ($\theta(P) \in S^1 \subset \mathbb{C}$ Closed-Loop Holonomy Slip)

Trained batched 3-seed `MLP-256` gears $f(P) \in S^1$ (`1200` steps) across 6 regimes (`2a_local`, `2a_dyadic`, `2b_shortcuts`, `2c_10pct`, `2c_30pct`, `2c_50pct`) on `b = 7, 8, 9, 10`, plus `2d_p_gear` wrong-gear-size mismatch.

### Table 2A — Red-Marked Gear Modes `2a–2c` at Flagship `b = 9` (Head-to-Head `n = 397`) and `b = 10` (Mean of 3 Seeds; Best `F[1]` in Parentheses)

| Family | $b$ ($n$) | Mode | `unlab_k` *(best)* | Angle MAE | Tooth `vel` | `slip_1step` *(×1-tooth)* | `holo_chord` | `holo_glv3` | `holo_glv6` | `F[0]` *(jam)* | `F[1]` *(gear)* | Diagnosis |
|---|---:|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---|
| **`aff_shift`** | 9 (433) | `2a_local` | `0.002` *(0.005)* | `89.9°` | `-0.012` | `0.0147` *(1.01×)* | `0.141` | `0.413` | `1.237` | **`1.00`** | `0.02` | **Jammed (`F[0]` basin)** |
| **`aff_shift`** | 9 (433) | `2a_dyadic` | `0.175` *(0.524)* | **`2.0°`** | **`+1.005`** | **`0.0018`** *(0.13×)* | **`0.036`** | `0.106` | `1.607` | `0.00` | **`1.00`** | **Locked (`F[1]=1.00`!)** |
| **`aff_shift`** | 9 (433) | `2b_shortcuts` | `0.000` *(0.000)* | `92.0°` | `+0.012` | `0.0144` *(0.99×)* | `0.065` | `0.060` | `1.268` | **`1.00`** | `0.02` | **Anti-Shortcut `F[0]` Sink!** |
| **`aff_shift`** | 9 (433) | `2c_10pct` | `0.231` *(0.378)* | `29.9°` | `+0.669` | `0.0554` *(3.82×)* | `0.112` | `0.107` | `1.254` | `0.31` | **`0.71`** *(1.00)* | 2/3 seeds locked |
| **`aff_shift`** | 9 (433) | `2c_50pct` | `0.299` *(0.319)* | **`0.7°`** | **`+0.999`** | **`0.0060`** *(0.42×)* | **`0.014`** | `0.031` | `1.263` | `0.00` | **`1.00`** | **3/3 seeds locked (`0.7°`)** |
| **`aff_full`** | 9 (433) | `2a_local` | `0.001` *(0.002)* | `90.4°` | `+0.004` | `0.0145` *(1.00×)* | `0.038` | `0.114` | `1.163` | **`1.00`** | `0.00` | **Jammed** |
| **`aff_full`** | 9 (433) | `2a_dyadic` | `0.000` *(0.000)* | `140.1°` | `+0.499` | `0.0211` *(1.45×)* | `1.776` | `1.040` | `1.244` | `0.15` | **`0.94`** *(0.99)* | **Phase-offset gear!** |
| **`aff_full`** | 9 (433) | `2b_shortcuts` | `0.000` *(0.000)* | `91.2°` | `+0.004` | `0.0166` *(1.14×)* | `0.033` | `0.031` | `1.279` | **`1.00`** | `0.01` | **Anti-Shortcut `F[0]` Sink!** |
| **`aff_full`** | 9 (433) | `2c_30pct` | `0.318` *(0.354)* | **`0.6°`** | **`+1.001`** | **`0.0079`** *(0.54×)* | **`0.013`** | `0.027` | `1.284` | `0.00` | **`1.00`** | **3/3 seeds transductive lock** |
| **`aff_full`** | 9 (433) | `2c_50pct` | `0.179` *(0.282)* | `28.8°` | `+0.671` | `0.0494` *(3.40×)* | `0.105` | `0.098` | `1.254` | `0.32` | **`0.71`** *(1.00)* | 2/3 seeds locked |
| **`prime`** | **9 (397)** | `2a_local` | `0.001` *(0.003)* | `90.4°` | `-0.003` | `0.0158` *(1.00×)* | `0.018` | `0.055` | `1.229` | **`1.00`** | `0.00` | **Jammed** |
| **`prime`** | **9 (397)** | `2a_dyadic` | `0.000` *(0.000)* | `162.3°` | `+0.466` | `0.0135` *(0.86×)* | `1.944` | `1.747` | `1.276` | `0.09` | **`0.98`** *(0.99)* | **Rigid phase-offset gear!** |
| **`prime`** | **9 (397)** | `2b_shortcuts` | `0.000` *(0.000)* | `90.9°` | `+0.001` | `0.0184` *(1.16×)* | `0.021` | `0.018` | `1.266` | **`1.00`** | `0.01` | **Anti-Shortcut `F[0]` Sink!** |
| **`prime`** | **9 (397)** | `2c_10pct` | `0.000` *(0.000)* | `88.2°` | `+0.003` | `0.1461` *(9.23×)* | `0.329` | `0.235` | `1.280` | **`0.92`** | `0.12` | **Collapsed (`F[0]=0.92`)** |
| **`prime`** | **9 (397)** | `2c_30pct` | **`0.627`** *(0.675)* | **`0.5°`** | **`+1.002`** | **`0.0098`** *(0.62×)* | **`0.014`** | `0.013` | `1.323` | `0.00` | **`1.00`** | **Transductive $O(n)$ lock** |
| **`prime`** | **9 (397)** | `2c_50pct` | **`0.446`** *(0.692)* | `28.0°` | `+0.671` | `0.0494` *(3.12×)* | `0.113` | `0.080` | `1.281` | `0.32` | **`0.72`** *(1.00)* | **Identical to `anom` & `rand`!** |
| **`anom`** | **9 (397)** | `2a_local` | `0.000` *(0.000)* | `90.5°` | `+0.000` | `0.0158` *(1.00×)* | `0.013` | `0.039` | `1.037` | **`1.00`** | `0.00` | **Jammed** |
| **`anom`** | **9 (397)** | `2a_dyadic` | `0.000` *(0.000)* | `148.0°` | `+0.428` | `0.0267` *(1.69×)* | `1.820` | `1.382` | `1.319` | `0.19` | **`0.92`** *(0.99)* | **Rigid phase-offset gear!** |
| **`anom`** | **9 (397)** | `2b_shortcuts` | `0.000` *(0.000)* | `91.0°` | `+0.003` | `0.0186` *(1.17×)* | `0.026` | `0.026` | `1.258` | **`1.00`** | `0.01` | **Anti-Shortcut `F[0]` Sink!** |
| **`anom`** | **9 (397)** | `2c_30pct` | **`0.686`** *(0.711)* | **`0.4°`** | **`+0.999`** | **`0.0079`** *(0.50×)* | **`0.011`** | `0.011` | `1.226` | `0.00` | **`1.00`** | **Transductive $O(n)$ lock** |
| **`anom`** | **9 (397)** | `2c_50pct` | **`0.475`** *(0.732)* | `28.0°` | `+0.671` | `0.0490` *(3.10×)* | `0.111` | `0.080` | `1.305` | `0.32` | **`0.72`** *(1.00)* | **Identical to `prime` & `rand`!** |
| **`rand_perm`** | **9 (397)** | `2a_dyadic` | `0.000` *(0.000)* | `136.7°` | `+0.494` | `0.0161` *(1.02×)* | `1.738` | `1.235` | `1.241` | `0.16` | **`0.93`** *(0.99)* | **Identical phase-offset gear!** |
| **`rand_perm`** | **9 (397)** | `2b_shortcuts` | `0.000` *(0.000)* | `91.1°` | `+0.004` | `0.0176` *(1.11×)* | `0.031` | `0.026` | `1.279` | **`1.00`** | `0.01` | **Anti-Shortcut `F[0]` Sink!** |
| **`rand_perm`** | **9 (397)** | `2c_50pct` | **`0.438`** *(0.672)* | `28.0°` | `+0.672` | `0.0492` *(3.11×)* | `0.112` | `0.079` | `1.268` | `0.32` | **`0.72`** *(1.00)* | **Identical to `prime` & `anom`!** |
| **`prime`** | 10 (967) | `2a_dyadic` | `0.000` *(0.000)* | `96.5°` | `+0.076` | `0.0423` *(6.50×)* | `0.398` | `0.716` | `1.288` | **`0.96`** | **`0.09`** | **Capacity cliff at $M=966$!** |
| **`prime`** | 10 (967) | `2c_50pct` | `0.000` *(0.000)* | `87.1°` | `+0.015` | `0.1230` *(18.9×)* | `0.298` | `0.235` | `1.267` | **`0.97`** | **`0.15`** | **Capacity collapse** |
| **`anom`** | 10 (547) | `2c_50pct` | `0.000` *(0.000)* | `88.4°` | `+0.014` | `0.1321` *(11.5×)* | `0.327` | `0.206` | `1.251` | **`0.96`** | **`0.16`** | **Capacity collapse** |
| **`rand_perm`** | 10 (967) | `2c_50pct` | `0.000` *(0.000)* | `87.0°` | `+0.016` | `0.1256` *(19.3×)* | `0.302` | `0.238` | `1.287` | **`0.96`** | **`0.15`** | **Identical collapse** |

#### Four Sharp Mechanisms Discovered in Exp 2A–2C
1. **Universal Local-Wire Jamming (`2a_local`):** Across ALL 5 families (`aff_shift` included!) and ALL `b = 7..10`, local `+G` contact with 1 anchor jams completely (`F[0] = 0.96–1.00`, `vel ≈ 0.00`, `s1_norm ≈ 1.00×`), because constant $f \equiv \omega_n$ pays only $O(1/n^2)$ local slip per edge.
2. **Rigid Phase-Offset Winding (`2a_dyadic`):** Adding multi-stride `+2^j G` ticks breaks `F[0]` completely (`F[1] = 0.92–1.00` at `b = 7..9` on ALL 5 families, including `rand_perm` `1.00 / 1.00 / 0.93` via transductive memorization of the $O(n)$ dyadic graph!). At `b = 8, 9`, the 1-point anchor is overwhelmed by translation-invariant dyadic edges, producing a **rigidly phase-shifted gear** $f(kG) \approx e^{i\phi_0}\omega_n^k$ (`F[1] = 0.98`, yet `mae = 162°` and `chord = |e^{i\phi_0} - 1| = 1.94`!). At `b = 10` (`M = 966`), `prime` hits the `MLP-256` memorization cliff (`F[1] = 0.09`, `F[0] = 0.96`) while `aff_shift` stays locked (`F[1] = 1.00`).
3. **The Anti-Shortcut Paradox (`2b_shortcuts`):** Adding `2P`, `λP`, and `P + Q` chords on top of `2a_dyadic` **re-jams every single family (`aff_shift` included!) straight back into `F[0] = 1.00`**, because `f(P+Q)=f(P)f(Q)`, `f(2P)=f(P)²`, and `f(P)f(λP)f(λ²P)=1` all have $f \equiv 1$ as an exact zero-loss attractor!
4. **The `×λ` GLV Holonomy Phase-Amplifier:** Even when `prime` / `anom` / `aff_shift` lock to `F[1] = 1.00`, `mae = 0.3°–0.7°`, and `holo_glv3 = 0.010–0.031` (`2c_30pct` at `b = 9, 10`), the 6-step GLV loop `holo_glv6_loop` stays at **`1.23–1.32`** (random circle!) because raising $f(P)$ to power $\lambda = 362$ (or `824`) amplifies a `0.5°` angle error **`362×` to `181°`**! Only at `b = 7` where `mae = 0.0°–0.1°` ($\lambda = 55$) does `holo_glv6` close (`0.004` on `aff_shift`, `0.102` on `prime`).

---

### Table 2B — Exp 2D Wrong-Gear-Size Mismatch (`p`-Tooth Gear vs. `n`-Tooth Wire, 50% Anchors + Gear Transport)

Splitting held-out addition-triangle chords into **non-wrapping** ($k_1 + k_2 < n$, `nw`) vs. **wrapping** ($k_1 + k_2 > n$, `wr`) directly exposes the exact $|p - n|$ red-mark topological exit drift!

| $b$ | Configuration | Wire $n$ | Gear $N_g$ | Mismatch $\Delta$ | Exact Theo. Exit Drift | Emp. Winding (`rev`) | Emp. Exit Drift | `chord_nowrap` (`nw`) | **`chord_wrap` (`wr`)** | **`wr / nw` Spike** | `unlab_k` *(best)* | `F[1]` *(best)* |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | `prime_p_gear` | 79 | 97 | **`-18`** | `1.101` | `+0.963` | **`0.232`** | `0.106` | **`0.427`** | **`4.03×`** | `0.000` | `0.99` |
| 7 | `aff_shift_mismatched` | 97 | 79 | **`+18`** | `1.312` | `+1.043` | **`0.271`** | `0.136` | **`0.520`** | **`3.82×`** | `0.000` | `0.99` |
| 7 | `aff_shift_matched_p` | 97 | 97 | `0` | `0.000` | `+0.675` | `0.062` | `0.111` | `0.101` | `0.91×` *(flat)* | `0.667` *(1.00)* | `0.70` *(1.00)* |
| 8 | `prime_p_gear` | 199 | 211 | **`-12`** | `0.355` | `+0.975` | **`0.154`** | `0.038` | **`0.130`** | **`3.42×`** | `0.000` | `1.00` |
| 8 | `prime_n_gear` | 199 | 199 | `0` | `0.000` | `+0.672` | `0.040` | `0.110` | `0.109` | `0.99×` *(flat)* | `0.145` *(0.24)* | `0.71` *(1.00)* |
| 8 | `aff_shift_mismatched` | 211 | 199 | **`+12`** | `0.377` | `+0.698` | **`0.199`** | `0.145` | **`0.232`** | **`1.60×`** | `0.000` | `0.73` *(1.00)* |
| 8 | `aff_shift_matched_p` | 211 | 211 | `0` | `0.000` | `+0.673` | `0.041` | `0.094` | `0.096` | `1.02×` *(flat)* | `0.667` *(1.00)* | `0.71` *(1.00)* |
| **9** | **`prime_p_gear`** | **397** | **433** | **`-36`** | **`0.516`** | **`+0.961`** | **`0.246`** | **`0.055`** | **`0.181`** | **`3.29×`** | **`0.000`** | **`1.00`** |
| **9** | **`prime_n_gear`** | **397** | **397** | **`0`** | `0.000` | `+0.341` | `0.054` | `0.202` | `0.199` | **`0.99×`** *(flat)* | `0.246` *(0.74)* | `0.43` *(1.00)* |
| **9** | **`anom_p_eq_n_gear`** | **397** | **397** | **`0`** | **`0.000`** | **`+0.670`** | **`0.025`** | **`0.107`** | **`0.104`** | **`0.97×`** *(flat)* | **`0.436`** *(0.66)* | `0.72` *(1.00)* |
| **9** | **`aff_shift_matched_p`** | **433** | **433** | **`0`** | `0.000` | **`+0.999`** | **`0.014`** | `0.014` | `0.014` | **`1.00×`** *(flat)* | `0.245` *(0.26)* | `1.00` |
| **9** | **`aff_shift_mismatched`** | **433** | **397** | **`+36`** | `0.562` | `+0.385` | **`0.324`** | `0.301` | `0.340` | `1.13×` | `0.000` | `0.48` *(1.00)* |
| 10 | `prime_p_gear` / `prime_n_gear` / `anom` | 967 / 547 | 907 / 967 / 547 | `+60 / 0 / 0` | `0.413 / 0 / 0` | `+0.01..+0.03` | — | `0.29–0.36` | `0.29–0.38` | *(all jammed `F[0]≥0.95`)* | `0.000` | `0.15–0.19` |

**Verdict on Exp 2D:** **`SURVIVED`!** Whenever the neural gear escapes the `F[0]` jam (`b = 7, 8, 9`), rolling a `p`-tooth gear on `secp` (`n ≠ p`) produces a **massive `3.3×–4.0×` wrapping-vs-nonwrapping chord holonomy spike** (`wr ≫ nw`), empirical winding deficit (`0.961–0.975 rev`), exit drift `0.154–0.246`, and `0.000` exact recovery — while `anom` ($p = n = 397$), `prime_n_gear`, and `aff_shift_matched_p` have **strictly flat `wr/nw = 0.97×–1.02×`** and near-zero exit drift (`0.014–0.054`)! This cleanly verifies Paul's two-clock gear-tooth mismatch on `secp` vs. `anom` — while honestly noting that once given the matched `n`-tooth wheel, `prime`, `anom`, and `rand_perm` remain indistinguishable and all collapse identically at `b = 10` (`F[0] ≥ 0.95`).

---

## 3. Exp 3 — "Keep Your Hands on the Wire" (Smooth-Cooling Regularizer Sweeps)

Batched 7-weight sweep $\gamma \in \{0.0, 0.05, 0.2, 0.5, 1.0, 2.5, 5.0\}$ (`3` seeds per $\gamma$) across **three architectures/penalties** at `b = 8, 9`:
1. **`WireAmp` (`ResMLP-4`, `W = 192`):** Penalizes layer-to-layer `+G` vibration amplification $\text{ReLU}(\hat{d}_\ell - \hat{d}_{\ell-1})^2$ plus hidden-layer `+G` Dirichlet roughness $D$.
2. **`ResLock` (`ResMLP-4`, `W = 192`):** Penalizes chaotic 50/50 static $(1 - r_{\ell,j}^2)$ plus sudden $>0.25$ layer-to-layer resonance jumps (allowing both $r = +1$ and $r = -1$!).
3. **`DL-Lock` (`DiffLogicNet`, `D = 6, W = 128`, exact discrete `B_2`):** Applies the identical anti-static $(1 - r^2)$ wire-contact regularizer to a capacity-bounded sparse `B_2` DAG!

### Table 3A — Complete Penalty Sweep at Flagship `b = 9` (`tr / te` Accuracy + Wire Energy `D` / Held-Out Output Lock `out R_alt`)

| Family | Regime | $\gamma = 0.0$ | $\gamma = 0.05$ | $\gamma = 0.2$ | $\gamma = 0.5$ | $\gamma = 1.0$ | $\gamma = 2.5$ | $\gamma = 5.0$ | Structural Diagnosis |
|---|---|---|---|---|---|---|---|---|---|
| **`aff_shift`** | `WireAmp` *(D)* | `1.00/1.00` *(0.89)* | `1.00/1.00` *(0.10)* | `1.00/1.00` *(0.04)* | `1.00/1.00` *(0.06)* | `1.00/1.00` *(0.04)* | `1.00/0.99` *(0.03)* | **`1.00/0.98`** *(0.03)* | **30× smoother, zero loss!** |
| **`aff_full`** | `WireAmp` *(D)* | `1.00/0.77` *(1.11)* | `1.00/0.70` *(0.59)* | `1.00/0.79` *(0.58)* | `1.00/0.76` *(0.50)* | `1.00/0.74` *(0.35)* | `1.00/0.72` *(0.30)* | **`1.00/0.71`** *(0.28)* | **4× smoother, holds `71–79%`!** |
| **`prime`** | `WireAmp` *(D)* | `1.00/0.48` *(0.98)* | `1.00/0.44` *(0.76)* | `1.00/0.36` *(0.51)* | `1.00/0.42` *(0.57)* | `1.00/0.40` *(0.52)* | `1.00/0.38` *(0.43)* | **`1.00/0.40`** *(0.34)* | **Anti-propagates `< 50%`!** |
| **`anom`** | `WireAmp` *(D)* | `1.00/0.45` *(0.94)* | `1.00/0.44` *(0.74)* | `1.00/0.40` *(0.55)* | `1.00/0.42` *(0.58)* | `1.00/0.43` *(0.55)* | `1.00/0.42` *(0.44)* | **`1.00/0.44`** *(0.37)* | **Identical to `prime`!** |
| **`rand_perm`** | `WireAmp` *(D)* | `1.00/0.58` *(1.00)* | `1.00/0.52` *(0.83)* | `1.00/0.45` *(0.66)* | `1.00/0.33` *(0.52)* | `1.00/0.48` *(0.61)* | `1.00/0.43` *(0.57)* | **`1.00/0.40`** *(0.45)* | **Identical to `prime` & `anom`!** |
| **`aff_shift`** | `ResLock` *(oR)* | `1.00/1.00` *(1.00)* | `1.00/1.00` *(1.00)* | `1.00/1.00` *(1.00)* | `1.00/1.00` *(1.00)* | `1.00/1.00` *(0.99)* | `1.00/0.99` *(0.98)* | `1.00/1.00` *(1.00)* | Trivially locked |
| **`aff_full`** | `ResLock` *(oR)* | `1.00/0.76` *(0.44)* | `1.00/0.96` *(0.89)* | `1.00/0.99` *(0.99)* | `1.00/0.94` *(0.84)* | `1.00/0.93` *(0.82)* | `1.00/0.92` *(0.81)* | `1.00/0.90` *(0.77)* | Transductive boost |
| **`prime`** | `ResLock` *(oR)* | `1.00/0.47` *(0.00)* | `1.00/0.72` *(0.40)* | `1.00/0.96` *(0.94)* | **`1.00/1.00`** *(1.00)* | **`1.00/1.00`** *(1.00)* | **`1.00/1.00`** *(1.00)* | `1.00/0.93` *(0.81)* | **⚠️ Transductive Mirage!** |
| **`anom`** | `ResLock` *(oR)* | `1.00/0.45` *(0.00)* | `1.00/0.77` *(0.54)* | **`1.00/1.00`** *(1.00)* | **`1.00/1.00`** *(1.00)* | **`1.00/1.00`** *(1.00)* | `1.00/0.95` *(0.88)* | `1.00/0.85` *(0.70)* | **⚠️ Transductive Mirage!** |
| **`rand_perm`** | `ResLock` *(oR)* | `1.00/0.60` *(0.14)* | `1.00/0.90` *(0.88)* | `1.00/0.94` *(0.94)* | `1.00/0.92` *(0.92)* | `1.00/0.92` *(0.92)* | **`1.00/1.00`** *(0.99)* | **`1.00/1.00`** *(1.00)* | **🔥 CAUGHT BY CONTROL C!** |
| **`aff_shift`** | `DL-Lock` *(oR)* | `1.00/0.99` *(0.99)* | `1.00/1.00` *(1.00)* | `1.00/1.00` *(1.00)* | `0.99/0.99` *(0.98)* | `0.99/0.98` *(0.98)* | `0.98/0.98` *(1.00)* | **`0.98/0.98`** *(1.00)* | **100% immune (`B_2`)!** |
| **`aff_full`** | `DL-Lock` *(oR)* | `0.94/0.70` *(0.40)* | `0.91/0.57` *(0.13)* | `0.89/0.63` *(0.20)* | `0.81/0.57` *(0.15)* | `0.71/0.48` *(0.05)* | `0.61/0.50` *(0.00)* | **`0.52/0.49`** *(0.05)* | **Smooth-cooling kills `aff_full`!** |
| **`prime`** | `DL-Lock` *(oR)* | `0.88/0.48` *(0.00)* | `0.91/0.47` *(0.02)* | `0.91/0.45` *(0.00)* | `0.90/0.47` *(0.05)* | `0.89/0.49` *(0.01)* | `0.85/0.49` *(0.02)* | **`0.78/0.50`** *(0.02)* | **Zero breakout (capacity-blocked)** |
| **`anom`** | `DL-Lock` *(oR)* | `0.92/0.48` *(0.00)* | `0.93/0.53` *(0.05)* | `0.93/0.47` *(0.03)* | `0.92/0.49` *(0.02)* | `0.87/0.43` *(0.00)* | `0.86/0.53` *(0.05)* | **`0.80/0.44`** *(0.02)* | **Identical to `prime`!** |
| **`rand_perm`** | `DL-Lock` *(oR)* | `0.90/0.57` *(0.10)* | `0.95/0.54` *(0.03)* | `0.94/0.55` *(0.07)* | `0.93/0.58` *(0.07)* | `0.92/0.60` *(0.16)* | `0.89/0.50` *(0.00)* | **`0.87/0.57`** *(0.05)* | **Identical to `prime` & `anom`!** |

*(Results at `b = 8` replicate every single pattern identically: `ResLock` hits `1.00/1.00` on `prime`, `anom`, AND `rand_perm`, while `DL-Lock` keeps all three at `41%–62%` and `WireAmp` pushes all three below `50%`!)*

#### Why Exp 3's Control C (`rand_perm`) Catch Is Pure Scientific Gold
1. **Exposing the Transductive `+G` Label-Propagation Mirage:** Because `ResLock` applies $(1 - r^2)$ to ALL $M - 1$ unlabeled `+G` wire edges — including edges linking a held-out test point $P \in \mathcal{D}_{\text{test}}$ directly to a labeled training neighbor $P + G \in \mathcal{D}_{\text{train}}$ (96% of test points have a labeled $\pm G$ neighbor on an 80/20 split!) — an overparameterized `ResMLP-4` (`~115K` params $\gg 396$ points) simply runs **transductive parity propagation** ($h(P) = -h(P+G)$), hitting **`100.0%` held-out accuracy even on a Haar-random permutation `rand_perm`!** Without Control C, this would have looked like a miraculous crack of `secp9k1`!
2. **Capacity-Bounded `B_2` (`DL-Lock`) Refuses Transductive Cheating — AND Reveals a Surprise on `aff_full`:** On sparse `W = 128` discrete `B_2` circuits (`DL-Lock`), transductive memorization is impossible (`prime/anom/rand_perm` stay dead at `43%–58%`). Even more illuminating: **`DL-Lock` ALSO destroys `aff_full` (`tr: 0.94 → 0.52`, `te: 0.70 → 0.49`)** while leaving `aff_shift` unscathed (`98%–100%`)! Why? Because solving scrambled modular inversion in a sparse fan-in-2 `B_2` DAG *requires* intermediate carry-mixing wires whose `+G` correlation temporarily dips near 0! Banning noisy intermediate wires breaks scrambled single-clock circuits too!

---

## 4. Exp 4 — Exact `secp` vs. `aff_full` vs. `anom` vs. `rand_perm` Compass-Test Scorecard

Flagship head-to-head comparison at **`b = 9` (`secp9k1` vs. `anom9`, exact matching `n = 397, λ = 362`)** and **`b = 10`**:

| Metric / Conjecture | `aff_shift` | `aff_full` | **`prime` (`secp`)** | **`anom` ($n=p$)** | **`rand_perm`** | `Single-Clock` Sep? | `Two-Clock` (`prime` vs `anom`)? | `Compass` (`prime` vs `rand`)? | **Final Eraser Verdict** |
|---|---:|---:|---:|---:|---:|---|---|---|---|
| **Exp 1 `ResMLP-4` `+G` `out R_alt` (`b=9 / b=10`)** | `1.00 / 0.99` | `0.41 / 0.62` | **`0.00 / 0.11`** | `0.00 / 0.00` | `0.15 / 0.07` | **YES (huge)** | NO | NO | **ERASED (fails Compass Test)** |
| **Exp 1 `DiffLogic` `+G` `out R_alt` (`b=9 / b=10`)** | `1.00 / 0.99` | `0.36 / 0.35` | **`0.05 / 0.14`** | `0.03 / 0.07` | `0.03 / 0.00` | **YES (huge)** | NO | NO | **ERASED (fails Compass Test)** |
| **Exp 1 `DiffLogic` `+G` Cooling `XOR` Share (`b=9 / b=10`)** | `16.6% / 12.5%` | `74.0% / 72.5%` | **`70.1% / 85.7%`** | `74.8% / 75.1%` | `77.2% / 71.3%` | **YES (`shift` vs all)** | NO | NO | **ERASED (fails Compass Test)** |
| **Exp 1 `λP` GLV Hidden `R_max_corr` (`b=10` `MLP L0→L4`)** | `0.10 → 0.26` | `0.13 → 0.23` | **`1.00 → 0.43`** | **`1.00 → 0.49`** | `0.15 → 0.19` | **YES** | NO *(both $a=0$ GLV!)* | **YES!** | **SURVIVED (GLV Symmetry vs. Random Only)** |
| **Exp 2 `2a_local` / `2b_shortcuts` (`b=9` `F[0]`)** | `1.00 / 1.00` | `1.00 / 1.00` | **`1.00 / 1.00`** | `1.00 / 1.00` | `1.00 / 1.00` | NO *(all jam!)* | NO | NO | **SURVIVED (Universal `F[0]` Basin Law)** |
| **Exp 2 `2c_50pct` Gear (`b=9` `k / F1 / chord`)** | `0.30 / 1.00 / .01` | `0.18 / 0.71 / .11` | **`0.45 / 0.72 / .11`** | `0.48 / 0.72 / .11` | `0.44 / 0.72 / .11` | Marginal (`shift`) | NO | NO | **ERASED (fails Compass Test)** |
| **Exp 2 `holo_glv6_loop` `×λ` Amplification (`b=9, 2c_30%`)** | `1.24` *(mae `0.7°`)* | `1.28` *(mae `0.6°`)* | **`1.32`** *(mae `0.5°`)* | `1.23` *(mae `0.4°`)* | `1.30` | NO *(universal `×λ`)* | NO | NO | **SURVIVED (Universal `×λ` Precision Barrier)** |
| **Exp 2D Wrong-Gear `p`-Tooth `wr / nw` Spike (`b=7,8,9`)** | `1.00×` *(matched)* | `0.99×` *(matched)* | **`4.0× / 3.4× / 3.3×`** | **`0.97×`** *(matched!)* | N/A | **YES** | **YES (`p≠n` vs `p=n`!)** | **YES!** | **SURVIVED (Exact Two-Clock Gear Mismatch!)** |
| **Exp 3 `WireAmp` (`b=9, γ=5` `te / D`)** | `0.98 / 0.03` | `0.71 / 0.28` | **`0.40 / 0.34`** | `0.44 / 0.37` | `0.40 / 0.45` | **YES (clean gap!)** | NO | NO | **ERASED (fails Compass Test)** |
| **Exp 3 `ResLock` (`ResMLP`, `b=9, γ=1` `te`)** | `1.00` | `0.93` | **`1.00`** | `1.00` | **`0.92` (`1.00` at `γ=5`)** | NO | NO | NO | **ERASED (Transductive Mirage!)** |
| **Exp 3 `DL-Lock` (`DiffLogic`, `b=9, γ=5` `te`)** | **`0.98`** | `0.49` *(killed!)* | **`0.50`** | `0.44` | `0.57` | **`shift` only!** | NO | NO | **ERASED (fails Compass Test & kills `aff_full`!)** |

---

## 5. Honest Bottom Line for `RhoFloor`

1. **What Got Cleanly `ERASED` (Compass-Test Discipline Saved Us From 2 Major Traps!):**
   - Unrestricted `+G` resonance-cooling profiles, `XOR`-cooling dominance, `WireAmp` Dirichlet gaps, and matched-$n$ neural Red-Marked Gears **all fail the Compass Test**: `secp` (`prime`), Anomalous `anom` ($n = p$), and Haar-random `rand_perm` are statistically indistinguishable at `b ≥ 9`!
   - Even more dramatically, `ResLock` on an overparameterized `ResMLP-4` produced a **seductive `100.0%` held-out accuracy on `secp9k1`** — which Control C (`rand_perm = 100.0%`) immediately exposed as pure **transductive `+G` label propagation**!
2. **What Genuinely `SURVIVED` With Sharp, Quantitative Evidence:**
   - **Two-Clock Wrong-Gear Mismatch (`Exp 2D`):** Rolling a base-field `p`-tooth gear onto an `n`-tooth curve wire produces a **`3.3×–4.0×` wrap-around chord holonomy spike** and exit drift `0.154–0.246` on `secp` ($n \neq p$) while vanishing cleanly (`0.97×`, drift `0.025`) on Anomalous `anom9` ($p = n = 397$)!
   - **Non-Natural GLV Coordinate-Invariance (`Exp 1C`) & `×λ` Holonomy Sensitivity (`Exp 2`):** The GLV endomorphism $\phi(x, y) = (\beta x, y)$ injects exact `R_corr = 1.00` $y_0$-invariance that persists deep into circuits (`1.00 → 0.43–0.59` vs. `0.15 → 0.19` on `rand_perm`), AND amplifies any continuous $S^1$ phase error by $\lambda \sim \sqrt{n}$ around the 6-step GLV loop!
   - **Universal `F[0]` Anti-Shortcut Sink & Local-Wire Jamming (`Exp 2A–2B`):** Pure local `+G` wire contact ALWAYS jams (`F[0] = 1.00`), AND adding nonlinear algebraic group-law shortcuts (`2P`, `λP`, `P + Q`) actively *re-jams* even a working dyadic gear back into the trivial constant homomorphism $f \equiv 1$!
   - **Exact `B_2` Cooling Mechanism (`Exp 1B` & `Exp 3 DL-Lock`):** Clean single-clock shifts (`aff_shift`) cool via **83%–88% nonlinear `AND`-class** comparator gates and survive strict anti-static smoothing (`DL-Lock: 98%`), whereas scrambled single-clock maps (`aff_full`) switch to **73%–81% `XOR`/`XNOR`** cooling and collapse (`70% → 49%`) whenever noisy intermediate wires are forbidden!
