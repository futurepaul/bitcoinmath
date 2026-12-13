# Sketch 12 — The Vibrating Wire & The Red-Marked Gear *(`+G`/`2P`/`λP` Resonance Cooling & Closed-Loop `ZMod n` Gear Holonomy)*

- **Status:** `TESTED` (Ephemeral Colab `Tesla T4` GPU Microscope in [`colab-wire-gear/wire_gear_microscope.py`](colab-wire-gear/wire_gear_microscope.py), `0.55 CU` spent, session terminated & verified `0` active; complete empirical log & Compass-Test verdicts in [`wire-gear-results.md`](wire-gear-results.md))
- **Target Barrier:** Probing *inside* concrete Boolean (`B_2` `DiffLogicNet`) and continuous (`ResMLP-4`) circuits — and onto the unit-circle gear manifold $S^1 \subset \mathbb{C}$ — to test whether `secp256k1`'s two-clock group action (`+G`, `2P`, GLV `λP`) produces an observable **internal dynamical obstruction** that separates prime-order elliptic curves from single-clock modular maps (`aff_full` / `aff_shift`), anomalous one-clock curves (`n = p`, Smart's attack loophole), and Haar-random permutations (`rand_perm`).
- **Origin:** Paul's two brand-new physical intuitions (*"The Vibrating Wire"* and *"The Red-Marked Gear"*), building directly on Wave 19's Colab attack-toy microscope ([`colab-attack-results.md`](colab-attack-results.md)) and Sketch 02 ([`02-equivariant-cut-law.md`](02-equivariant-cut-law.md)).

---

## 1. Intuition

### Picture A — The Vibrating Wire (`+G`, `2P`, `λP` Resonance Cooling)
Imagine feeding a curve point $P = k \cdot G$ into the bottom of a circuit computing $\text{LSB}(k)$, and **plucking the input wire** by stepping $P \mapsto P + G$ (or doubling $P \mapsto 2P$, or applying the GLV cube-root twist $P \mapsto \lambda P = (\beta x, y)$):
- **At the Entrance (Layer 0):** Because elliptic-curve addition computes a modular rational inversion $\lambda_{\text{slope}} = (y_P - y_G)/(x_P - x_G) \bmod p$, stepping $P \mapsto P + G$ blasts all $b + 1$ input bits into ~50/50 white static (`V_0(+G) ≈ 0.50`, alternating resonance `R_alt,0(+G) ≈ 0.07–0.18`).
- **At the Exit (Layer $L$):** The true output $\text{LSB}(k)$ MUST vibrate in **pure 100% `0-1-0-1` lockstep** under $+G$ (`V_L(+G) = 1.00`, `R_alt,L(+G) = 1.00` on every $k \in \{1, \dots, n - 2\}$)!
- **Inside the Circuit (Layers $\ell = 1, \dots, L - 1$):** How does a real polynomial-size circuit get from hot 50/50 entrance static to a cold, crystal-locked `0-1-0-1` exit?
  - On a **Single-Clock scrambled map** $x = (a k + c) \bmod p$ (`aff_full`), the wire action $x \mapsto (x + a) \bmod p$ is a 2-branch carry map: hidden gates can progressively cancel carries layer-by-layer, producing a **monotone resonance-cooling ramp** ($R_{\max, \ell}(+G)$ climbing smoothly toward `1.0`) — and we can literally ask *which gates* (`XOR`/`XNOR` vs. nonlinear `AND`-class) generate each positive cooling jump $\Delta R_g(+G)$!
  - On **`secp`** (`prime`, $n \neq p$), does the circuit stay **thermally locked in 50/50 white static** across every hidden layer on held-out points — and what if we explicitly force **"Keep Your Hands on the Wire"** (penalizing wild layer-to-layer `+G` vibration amplification / chaotic static so the network cannot "teleport" past intermediate wire structure)?
  - **Paul's Loophole Check (`anom`, $n = p$):** Anomalous curves have the *exact same* elliptic coordinate geometry $(x, y) \in \mathbb{F}_p^2$ (even the exact same $n = 397, \lambda = 362$ at $b = 9$!) and identical hot ~50/50 entrance static — EXCEPT $n = p$ collapses the two clocks into one via Smart's $p$-adic lift! Watching whether gradient-trained `B_2` / `ResMLP` circuits treat `anom` identically to `secp` and `rand_perm` directly tests whether resonance-cooling is an intrinsic two-clock obstruction or a generic circuit-optimization barrier.

### Picture B — The Red-Marked Gear ($\theta(P) \in S^1 \subset \mathbb{C}$ Closed-Loop Holonomy Slip)
Instead of predicting a fragile binary parity bit, place an **$n$-tooth cogwheel** $f(P) \in S^1 \subset \mathbb{C}$ with a **red paint mark at 12 o'clock** ($1 = e^0$) directly onto the curve wire:
- Stepping along the wire $P \mapsto P + G$ should click the gear forward by **exactly one tooth**: $f(P + G) = e^{2\pi i / n} f(P)$, anchored by a single calibration mark $f(G) = e^{2\pi i / n}$.
- Algebraic shortcuts (`2P` doubling $f(2P) = f(P)^2$, GLV `λP` twist $f(\lambda P) = f(P)^\lambda$, addition chords $f(P + Q) = f(P) f(Q)$) act as **gear-train interlocks** that link distant teeth across the wheel.
- **Closed-Loop Holonomy Slip:** Walk around closed loops on the curve — the 1-step wire tick, random addition triangles $(P, Q, P+Q)$, and the **6-step GLV orbit loop** $P \to \lambda P \to \lambda^2 P \to -P \to -\lambda P \to -\lambda^2 P \to P$ — and measure whether the red paint mark returns cleanly to 12 o'clock or slips!
- **Wrong-Gear-Size Mismatch (`p`-tooth gear vs. `n`-tooth wire):** What happens when you force a **$p$-tooth gear** ($\omega_p = e^{2\pi i / p}$) onto an **$n$-tooth curve wire**?
  - On an **anomalous one-clock curve** ($n = p$), the gear teeth match the wire count exactly (`|p - n| = 0`, `0.000` theoretical exit drift!).
  - On **`secp`** ($n \neq p$), rolling a $p$-tooth gear around $n$ curve steps forces an irreducible **topological red-mark exit drift** of $|p - n|$ teeth (`|e^{2πi n / p} - 1| = 2|\sin(\pi |p - n|/p)|`, e.g., `29.93°` / chord `0.517` at `secp9k1`), directly manifesting the two-clock mismatch $p \neq n$ on $S^1$!

---

## 2. Conjectured Laws (Pencil Statements)

Let $E_p$ be a cyclic group of prime order $n$ represented on $d$-bit inputs $P \mapsto x(P) \in \{0, 1\}^d$, with wire shift $+G$ ($k \mapsto k + 1$), doubling $2P$ ($k \mapsto 2k$), and order-3 multiplier $\lambda P$ ($k \mapsto \lambda k$, $\lambda^2 + \lambda + 1 \equiv 0 \pmod n$).

- **Conjecture 12A (Layer-by-Layer Resonance-Cooling Law):**
  For any depth-$L$ circuit $C$ computing $\text{LSB}(k)$ (evaluated strictly on held-out inputs with zero $\pm P$ twin leakage), define for each non-degenerate gate $g$ at layer $\ell$ its **vibration rate** $V_g(\Delta) = \Pr_P[g(P) \neq g(P + \Delta)]$, **signed autocorrelation magnitude** $R_{\text{corr}, g}(\Delta) = |\operatorname{Corr}_P(g(P), g(P + \Delta))|$, and **pure alternating lockstep** $R_{\text{alt}, g}(\Delta) = \max(0,\, 2 V_g(\Delta) - 1)$.
  1. On single-clock affine circuits (`aff_shift`, `aff_full`), $R_{\max,\ell}(+G)$ cools monotonically across layers toward $1.0$, with a quantifiable attribution split between `XOR`/`XNOR` parity cancellation and nonlinear `AND`-class carry resolution.
  2. On `secp` (`prime`), bounded-depth `B_2` and `ResMLP-4` circuits trained by gradient descent remain **thermally locked** ($R_{\text{alt}} \approx 0$ beyond finite-sample noise) at every layer on held-out points — and **enforcing smooth wire-contact** ("Keep Your Hands on the Wire", penalizing layer-to-layer `+G` amplification or chaotic static $1 - r^2$) induces a **sharp accuracy/resonance phase-transition gap** separating single-clock `aff_full`/`aff_shift` from `secp`.

- **Conjecture 12B (Red-Marked Gear Holonomy & Two-Clock Mismatch Law):**
  Let $f : E_p \setminus \{\mathcal{O}\} \to S^1 \subset \mathbb{C}$ be a smooth/neural unit-circle gear trained under local $+G$ wire contact, algebraic shortcuts (`2P`, `λP`, addition chords), and optional partial anchors (`10%–50%`).
  1. **Local-Only Jamming vs. Global Shortcuts:** Pure local $+G$ wire contact with 1 anchor ($f(G) = \omega_n$) suffers an $O(1/n^2)$ trivial constant basin ($f \equiv \omega_n$, tooth velocity $\bar{\delta} \approx 0$, $F[0] \approx 1$), whereas adding multi-stride $+2^j G$ ticks and algebraic shortcuts cleanly locks single-clock `aff_shift` (`F[1] → 1.0`, holonomy slips `→ 0`) while `secp` remains holonomy-slipped unless a topological winding barrier is crossed.
  2. **Exact Two-Clock Exit Drift:** Any $p$-tooth gear ($\omega_p = e^{2\pi i / p}$) rolled along an $n$-tooth wire with $n \neq p$ incurs an unavoidable wrap-around chord holonomy floor of $2|\sin(\pi |p - n| / p)|$ on wrapping triangles $k_1 + k_2 > n$, vanishing identically on anomalous curves ($n = p$) and matched single-clock controls (`aff_shift_matched_p`) while appearing quantitatively on mismatched single-clock (`aff_shift_mismatched_nprime`).

---

## 3. Compass Test (Anti-Natural-Proofs Check)

We explicitly pre-register **BOTH** possible Compass-Test outcomes so we cannot fool ourselves:
- **Where Sketch 12 PASSES the Compass Test:**
  1. **GLV Coordinate-Invariance & 6-Step Holonomy Structure:** The GLV map $\phi(x, y) = (\beta x, y)$ is a true $O(b)$-cost coordinate automorphism of `secp` (and $a=0$ `anom`) that fixes $y_0$ identically (`R_corr,0(λP) = 1.0` on $y_0$!) — a structural invariant a Haar-random permutation `rand_perm` completely lacks!
  2. **Two-Clock `p`-Tooth vs. `n`-Tooth Mismatch (`|p - n|` Exit Drift):** Only curves with $n \neq p$ have a topological holonomy mismatch between the base-field clock $\mathbb{Z}_p$ and the group clock $\mathbb{Z}_n$; both `anom` ($n = p$) and single-clock maps have zero clock mismatch.
  3. **Optimization / Smooth-Cooling Constrained Lower Bounds:** Just like Sketch 10's CSQ barrier, proving that **smooth wire-contact constrained** circuits or local gradient gear-learners fail on `secp` does NOT trigger Razborov–Rudich — provided we state the exact model restriction honestly!
- **Where Sketch 12 FAILS the Compass Test (Explicit Kill Condition!):**
  - If an unconstrained `B_2` or `ResMLP` circuit's internal `+G` thermal-lock profile, smooth-cooling penalty cliff, OR neural Red-Marked Gear collapse looks **statistically indistinguishable across `secp` (`prime`), Anomalous `anom` ($n = p$), AND Haar-random `rand_perm`**, then that empirical signature **FAILS the Razborov–Rudich & Smart-Loophole Compass Test** as a candidate *unrestricted* two-clock circuit lower bound and MUST be marked **`ERASED (fails Compass Test)`** (or strictly scoped to *Single-Clock vs. Curve / Optimization-Barrier* only)!

---

## 4. Eraser Test Plan (4-Experiment Ephemeral Colab GPU Protocol)

Implemented in [`colab-wire-gear/wire_gear_microscope.py`](colab-wire-gear/wire_gear_microscope.py) across verified toy curves **`b = 6..10`** (`secp6k1`..`secp10k1`, including exact head-to-head **`b = 9`: `secp9k1` ($p=433, n=397, \lambda=362$) vs. `anom9` ($p=n=397, \lambda=362$)**), plus `aff_shift`, `aff_full`, and `rand_perm`:

| Experiment | Metric / Stress Test | Pre-Registered Survival Condition | Explicit Eraser Kill Condition |
|---|---|---|---|
| **Exp 1 — Vibrating Wire** | Layer-by-layer held-out `V_ℓ`, `R_max_alt`, `R_max_corr`, `R_mean_corr` under `+G`, `2P`, `λP` on `DiffLogicNet` (`D=6, W=128`) & `ResMLP-4` (`W=256`), plus `XOR` vs. `AND` cooling-jump attribution. | **Single-Clock Cooling:** `aff_full` / `aff_shift` show clear held-out `+G` cooling toward `R_alt → 0.8–1.0` while `prime` stays thermally locked (`< 0.35` at `b ≥ 9`). **Two-Clock Bonus:** `anom` separates from `prime` or `prime` separates from `rand_perm` beyond Layer-0 $y_0$ invariance. | If `prime`, `anom`, and `rand_perm` have identical held-out `+G` cooling profiles (`|ΔR_alt| < 0.08` at `b = 9, 10`), **ERASE** unrestricted `+G` cooling as a two-clock / non-natural separator (retain only Single-Clock vs. Curve separation!). |
| **Exp 2 — Red-Marked Gear** | Neural $S^1$ gear across Modes `2a_local`, `2a_dyadic`, `2b_shortcuts`, `2c_{10,30,50}%`, and `2d_p_gear` (`p`-tooth vs. `n`-tooth mismatch + `aff_shift_mismatched_nprime`). Measure `unlab_k`, `tooth_vel`, `slip_1step`, `holo_glv6_loop`, `holo_chord` (wrap vs. nowrap), `F[0]`, `F[1]`. | **Gear Locking:** Shortcuts or partial labels lock `aff_shift` (and test `aff_full`) with near-0 holonomy slip while exposing exact topological exit drift on `aff_shift_mismatched_nprime`. **Loophole Test:** Check whether `anom` ($n = p$) beats `prime` ($n \neq p$) at `b = 9` (`n = 397`). | If neural gears collapse identically on `prime`, `anom`, and `rand_perm` at `b ≥ 8` even with 50% labels + shortcuts (`unlab_k < 0.15`, `F[1] < 0.45`), **ERASE** neural $S^1$ gear holonomy as a `secp`-vs-`anom`/`rand_perm` separator! |
| **Exp 3 — Hands on the Wire** | Sweep $\gamma \in \{0, 0.05, 0.2, 0.5, 1.0, 2.5, 5.0\}$ for `WireAmp` (layer-to-layer `+G` amplification + Dirichlet budget) and `ResonanceLock` (anti-static $1 - r^2$ + smooth-cooling jump cap) on `ResMLP-4` and `DiffLogicNet` (`b = 8, 9`). | Clean phase-transition gap: `aff_shift` / `aff_full` survive high $\gamma$ with high train/test acc while `prime` collapses in train memorization OR test resonance. | If `prime`, `anom`, and `rand_perm` collapse along the exact same $\gamma$-curve (or if `aff_full` also collapses under `WireAmp`), record the exact boundary honestly and **ERASE** any false curve-vs-random claim! |
| **Exp 4 — Compass Scorecard** | Unified `b = 9` (`n = 397`) + `b = 10` cross-family scorecard directly contrasting `prime` vs. `aff_full`, `prime` vs. `anom`, and `prime` vs. `rand_perm`. | Every surviving claim backed by exact numbers and explicit model/scope boundaries. | Any metric failing `prime` vs. `rand_perm` or `prime` vs. `anom` is stamped **`ERASED (fails Compass Test)`**. |

---

## 5. Post-Experiment Verdict Summary (See [`wire-gear-results.md`](wire-gear-results.md))

- **`SURVIVED`:**
  1. **Exp 2D Wrong-Gear-Size Mismatch (`p`-tooth vs. `n`-tooth):** Rolling a `p`-tooth gear on `secp` (`n ≠ p`) produces a sharp **`3.3×–4.0×` wrap-vs-nowrap chord holonomy spike** (`wr ≫ nw`) and empirical exit drift `0.154–0.246` across `b = 7, 8, 9`, while Anomalous `anom9` (`p = n = 397`) stays strictly flat (`0.97×`, drift `0.025`).
  2. **Exp 1C `λP` GLV Coordinate-Invariance (`secp` vs. `rand_perm`):** Exact $y_0$-invariance pins `R_max_corr(λP) = 1.00 → 0.43–0.59` through hidden layers on `prime` (and $a=0$ `anom`), cleanly separating from `rand_perm` and non-GLV `anom8` (`0.15 → 0.19`).
  3. **Exp 2A–2B Universal `F[0]` Anti-Shortcut Sink & `×λ` GLV Precision Barrier:** Local `+G` universally jams (`F[0] = 1.00`), adding algebraic shortcuts (`2P, λP, P+Q`) actively re-jams even working dyadic gears back into `F[0] = 1.00`, and the 6-step GLV loop amplifies residual angular error by `×λ` (`0.5° → 181°` at `λ = 362`).
  4. **Exp 1B `AND` → `XOR` Cooling Attribution Flip:** `aff_shift` cools via **`83%–88%` nonlinear `AND`-class** gates (`DL-Lock` immune at `98%`), whereas `aff_full` flips to **`73%–81%` `XOR`/`XNOR`** cooling and collapses under `DL-Lock` (`70% → 49%`).
- **`ERASED (fails Compass Test)`:**
  1. **Exp 1A `+G` Thermal Lock & Exp 3 `WireAmp` Gap:** Cleanly separate Single-Clock (`aff_shift`/`aff_full`) from Curves, **but** `prime`, `anom` ($n=p$), and `rand_perm` are statistically indistinguishable at `b ≥ 9`.
  2. **Exp 2C Matched-$n$ Neural Gear (`b = 9, 10`):** Identical across `prime` (`k=0.446, F1=0.72`), `anom` (`0.475, 0.72`), and `rand_perm` (`0.438, 0.72`) at `b = 9`, and identically collapsed (`F[0] ≥ 0.96, k = 0.000`) at `b = 10`.
  3. **Exp 3 `ResLock` (`ResMLP-4`):** Exposed by Control C (`rand_perm = 100.0%`) as a **transductive `+G` label-propagation mirage** on overparameterized networks (completely absent on capacity-bounded `DiffLogicNet` `DL-Lock`).

