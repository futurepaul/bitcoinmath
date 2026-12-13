# Sketch 08 — Radio-FFT Crosstalk-Nulling & Split-Branch Beamforming Anti-Printer (`Avoid`) *(Crossing the Goldreich `NC⁰_3/4` Phase-Transition Cliff)*

- **Status:** `TESTING` (Eraser Test #6 implemented in [`tools/rhofloor-miner/src/beam_eraser.rs`](../tools/rhofloor-miner/src/beam_eraser.rs); empirical log in [`beam-eraser-results.md`](beam-eraser-results.md))
- **Target Barrier:** The exact **Goldreich `NC⁰_3/4` phase-transition wall** discovered by [`compress-eraser`](compress-eraser-results.md): on balanced nonlinear printers $y_i = x_a \oplus x_b x_c$ (`Goldreich3`) and $y_i = x_a \oplus x_b \oplus x_c x_d$ (`Goldreich4`), Exact Greedy Minority (`#SAT` oracle) stalls **100%** of printers at $k^* \le m + 1$, whereas pure local unit+linear freezing (`Baseline_AlgFreeze`) collapses to **`56%–83%`** success (`k* = 37–110`) because single output pins mix linear variables with quadratic `AND` crosstalk, yielding zero locally implied affine equations.
- **Grand-Sketch Anchors:**
  - **Korten (2021/2022), Ren–Santhanam–Wang (2022), Chen–Li (2024):** Deterministic polynomial-time `Avoid` for stretching `NC⁰_3` / `NC⁰_4` printers $\implies$ explicit non-natural circuit lower bounds ([`RangeAvoidanceDeepFloor.lean`](../RhoFloor/RangeAvoidanceDeepFloor.lean)).
  - **Goldreich's PRG (`NC⁰_k` Cryptographic Conjecture):** Breaking the trivial degree-2 linearization barrier $N > D_2(m) = \binom{m}{2} + m$ without $2^m$ dial enumeration.
  - **Paul's Radio-FFT / Directional-Antenna Hunch + Split-Branch Killing:** Treat the $N$ output pins of a stretching printer $G : \{0,1\}^m \to \{0,1\}^N$ as an $N$-element phased antenna array whose elements suffer quadratic `AND` crosstalk; form crosstalk-cancelling beams over $\mathbb{F}_2$, partition the dial hypercube along high-fanout hub dials, and steer output bits serially without ever enumerating $2^m$ dials.

---

## 1. The Exact Algebraic Setup

A general degree-2 stretching printer $G : \{0, 1\}^m \to \{0, 1\}^N$ ($N > m$) writes each output pin $i \in \{0, \dots, N-1\}$ in Algebraic Normal Form (ANF) over $\mathbb{F}_2$:
$$y_i(x) = c_i \oplus \langle \ell_i, x \rangle \oplus \bigoplus_{(u,v) \in E_i} x_u x_v \pmod 2.$$
In matrix form,
$$y(x) = c \oplus L x \oplus Q_{\text{mat}} z(x),$$
where $L \in \mathbb{F}_2^{N \times m}$ is the linear channel matrix, $z(x) \in \mathbb{F}_2^Q$ is the vector of distinct quadratic monomials $x_u x_v$ occurring in $G$ ($Q \le \binom{m}{2}$), and $Q_{\text{mat}} \in \mathbb{F}_2^{N \times Q}$ is the quadratic crosstalk matrix.

- On **`Goldreich3`** ($y_i = x_a \oplus x_b x_c \oplus c_i$), every row of $L$ has weight $1$ and every row of $Q_{\text{mat}}$ has weight $1$.
- On **`Goldreich4`** ($y_i = x_a \oplus x_b \oplus x_c x_d \oplus c_i$), every row of $L$ has weight $2$ and every row of $Q_{\text{mat}}$ has weight $1$.
- On **`QuadDense_d2`**, $L$ and $Q_{\text{mat}}$ are dense uniform random matrices over $\mathbb{F}_2$, giving the classical **linearization ceiling** $D_2(m) + 1 = \binom{m}{2} + m + 1$.

Why did `Baseline_AlgFreeze` fail on `Goldreich3/4`? Because conditioning a single gate $x_a \oplus x_b x_c = y_i$ leaves 4 satisfying triples out of 8 with **zero** forced variables and **zero** implied linear equations; `Baseline_AlgFreeze` could only succeed via rare direct birthday collisions of identical variable triples (`~O(m^{3/2})` for `Goldreich3`, `~O(m^2)` for `Goldreich4`).

We test **three genuinely stronger zero-enumeration beamforming strategies** head-to-head across `m = 10, 12, 16, 24, 32, 48, 64` (up to $2^{64}$ dials!).

---

## 2. The Three Beamforming Mechanisms & Exact Theorems

### Strategy A — Quadratic-Cancellation Beamforming (`Beam-Null`)

**Antenna-Nulling Principle:** Compute left-nullspace beam vectors $v \in \mathbb{F}_2^N$ satisfying $v^T Q_{\text{mat}} = 0$. Every such beam
$$B_v(x) := \bigoplus_{i \in \operatorname{supp}(v)} y_i(x) = v^T c \oplus (v^T L) x$$
**cancels 100% of all quadratic `AND` crosstalk** and collapses to a pure linear `XOR` channel! There are $r_{\text{beam}} = N - \operatorname{rank}_{\mathbb{F}_2}(Q_{\text{mat}})$ independent cancelled beams.

Taking a second-stage linear dependency $w$ among the rows $v^T L \in \mathbb{F}_2^m$ produces a single non-zero beam vector $u \in \mathbb{F}_2^N \setminus \{0\}$ satisfying
$$u^T [Q_{\text{mat}} \mid L] = 0.$$
Then $\bigoplus_{i \in \operatorname{supp}(u)} y_i(x) \equiv u^T c$ identically for **all** $2^m$ dials $x \in \{0, 1\}^m$. Choosing $y^* \in \{0, 1\}^N$ with $u^T y^* = 1 \oplus u^T c$ produces a **100%-certified `0 = 1` linear refutation** in deterministic polynomial time (running online row-by-row via forward elimination on $[Q_{\text{mat}} \mid L]$ with quadratic columns first, and in $O(1)$ per row via a hash-pivot + single-`u64` linear REF whenever $|E_i| \le 1$!).

**Exact Sub-Quadratic Scaling Theorem for Sparse Goldreich Printers (`Beam-Null`):**
- On **uniform `Goldreich3_Unif` and `Goldreich4_Unif`**, each output occupies one of $M = \binom{m}{2}$ quadratic bins. By the birthday paradox, $N$ outputs produce
  $$r_{\text{beam}} = N - \operatorname{rank}(Q_{\text{mat}}) \approx \frac{N^2}{2 \binom{m}{2}} \approx \frac{N^2}{m^2}$$
  pure crosstalk-cancelled linear beams (`2-XOR` edges on `Goldreich3`, `4-XOR` rows on `Goldreich4`).
- Those linear beams become linearly dependent as soon as $r_{\text{beam}} \approx c_0 m$ ($c_0 \approx 0.45$ for the Erdős–Rényi 2-XOR cycle threshold on `Goldreich3`, $c_0 \approx 1.0$ for 4-XOR on `Goldreich4`), giving:
  $$N^*_{\text{BeamNull}}(m) = \Theta(m^{3/2}) \ll \binom{m}{2} + m = \Theta(m^2)!$$
- On **banded/local `Goldreich3_Local`** (sliding window $w$), there are at most $(w - 1) m$ distinct quadratic pairs, so `Beam-Null` alone stalls at **pure linear stretch** $N^* = O(w \cdot m)$!
- On **hub-structured `Goldreich3_Hub`** (20% of dials hosting 70% of AND incidences), ~49% of AND gates land in only $\binom{0.2m}{2} \approx 0.02 m^2$ hub-hub pairs, slashing $N^*_{\text{BeamNull}}$ by $\sim 3\times\text{–}5\times$ below uniform!
- On **dense `QuadDense_d2`**, $\operatorname{rank}([Q_{\text{mat}} \mid L]) = \min(N, D_2(m))$, so `Beam-Null` alone is locked at the exact linearization wall $k^* = D_2(m) + 1$.

---

### Strategy B — Recursive Split-Branch Hub-Dial Killing (`Split-Branch`)

**Core Hypercube-Partition Theorem:** Pick a small set of $s$ hub dials $H = \{h_1, \dots, h_s\}$ ($s \le s_{\max}$, running in $O(2^s \cdot \operatorname{poly}(m, N))$ time — strictly $\operatorname{poly}(m)$ for $s = O(\log m)$!). Under any concrete assignment $\alpha \in \{0, 1\}^s$ to $H$:
- Every quadratic monomial $x_u x_v$ with $u \in H$ immediately collapses to `0` (if $\alpha_u = 0$) or the pure linear variable $x_v$ (if $\alpha_u = 1$).
- Thus a single global assignment $y^* \in \{0, 1\}^N$ is **100% provably unprintable across ALL $2^m$ dials** if we output a complete binary decision tree $T$ over dials such that **every leaf** $\ell$ (with path assignment $\alpha_\ell$) carries an independently verifiable algebraic refutation certificate $C_\ell$ proving that no $x$ matching $\alpha_\ell$ satisfies $G_i(x) = y^*_i$ for all $i \in C_\ell$.

We isolate and benchmark **three distinct architectures** of `Split-Branch` to measure exactly which ingredient breaks which barrier:

1. **`SplitBranch_Disjoint` (Greedy Hub Hitting-Set + Strictly Disjoint Output Blocks):**
   Greedily select $s$ hub dials $H$ hitting the maximum number of remaining quadratic `AND` edges (vertex cover of the quadratic graph). Partition the $N$ outputs into $2^s$ **strictly disjoint** minimal-certificate blocks $C_\alpha$ ($\alpha \in \{0, 1\}^s$) — each leaf $\alpha$ solves `Beam-Null` using only fresh unretired pins, commits $y^*|_{C_\alpha}$ to force `0 = 1` on branch $\alpha$, and retires $C_\alpha$.
   - *Tests the exact disjoint-block concatenation theorem* $y^* = (y^*|_{Y_0}, \dots, y^*|_{Y_{2^s-1}})$.

2. **`SplitBranch_Halve` (Greedy Hub Hitting-Set + Serialized Branch-Halving `Beam-Null`):**
   Notice that requiring blocks $Y_\alpha$ to be disjoint wastes pins: an already-frozen pin $i$ with fixed value $y^*_i$ remains a valid constraint on *every* other branch $\beta$! Maintain $2^s$ parallel `Beam-Null` systems `sys[0..2^s]` (one per branch $\alpha \in \{0, 1\}^s$) over the remaining $m - s$ free dials. At each pin $t = 0, 1, \dots, N-1$:
   - Count how many currently alive branches are linearly predicted at pin $t$ and would be killed by $y^*_t = 0$ vs. $y^*_t = 1$.
   - Choose $y^*_t \in \{0, 1\}$ to **kill at least half of all predicted live branches** (applying our Serialized Halving Theorem to the $2^s$ branches instead of $2^m$ dials!).
   - **Exact Barrier-Breaking Bound on `QuadDense_d2`:** Once each branch saturates its reduced monomial space of dimension $D_2(m - s) = \binom{m-s}{2} + (m-s)$, every subsequent pin halves the surviving branches, killing all $2^s$ branches by:
     $$k^*_{\text{Halve}} \approx D_2(m - s) + s + 1 = \binom{m - s}{2} + m + 1 < D_2(m) + 1!$$
     Choosing $s = \Theta(\log m)$ runs in polynomial time and **strictly beats the $\binom{m}{2} + m$ linearization ceiling even on dense random degree-2 printers** (by $\Theta(m \log m)$ pins — `15%–33%` for $m = 12..64$ with $s \le 8$), while on `Goldreich3_Hub` and `Goldreich4_Unif` each hub linearizes $\frac{2N}{m}$ (or up to $91\%$ on hubs!) of all outputs simultaneously!

3. **`SplitBranch_Adaptive` (Adaptive Recursive Tree Splitting + Causal Unit-Cascade + 2-XOR Pivot Splitting):**
   Only split a branch if it does not already admit a certified refutation! Crucially, on **`Goldreich3`** ($y_i = x_a \oplus x_b x_c$):
   - Fixing a single hub $x_{h_1} = 0$ collapses $\sim \frac{2N}{m}$ gates to **1-variable unit equations** $y_i = c_i \oplus x_{a_i}$.
   - Setting $y^*_i = c_i$ forces $x_{a_i} = 0$, which collapses $\sim \frac{2N}{m}$ *more* gates to units — triggering a **supercritical zero-percolation cascade** as soon as $\mu = \frac{2N}{m} > 1$ (pure linear stretch $N > m/2$!) that kills the entire $x_{h_1} = 0$ half-space using only $O(\sqrt{m})$ causally pruned pins!
   - On the surviving $x_{h_1} = 1$ branch, every gate touching $x_{h_1}$ in its AND becomes a **2-XOR** $x_u \oplus x_v = y_j \oplus c_j$. Freezing ONE unused 2-XOR pin $j$ to force $x_u \oplus x_v = 1$ (**Pin-Guided Pivot Split**) and splitting on $x_v \in \{0, 1\}$ forces $x_v = 0$ on the left child AND $x_u = 0$ on the right child — triggering the **exact same supercritical zero-percolation cascade on BOTH children**!
   - **Conjectured Linear-Stretch Collapse Theorem:** `SplitBranch_Adaptive` should achieve **~100% certified zero-enumeration avoidance on `Goldreich3_Unif`, `Goldreich3_Hub`, `Goldreich3_Local`, and `Goldreich3_CurveFit` at PURE LINEAR STRETCH $N = O(m)$ (`N/m ≈ 2–4`) at constant tree depth $s \le 2\text{–}4$ all the way to $m = 64$ ($2^{64}$ dials)** — while **exposing the sharp `Goldreich4_Unif` non-unit-cascade cliff** (because setting $x_h = 0$ in $x_a \oplus x_b \oplus x_c x_d$ leaves 2-XORs instead of 1-var units, shutting down the zero-percolation cascade!).

Every certificate from all three `Split-Branch` variants is independently machine-verified without $2^m$ enumeration (replaying each leaf's exact `UnitForce` / `Beam-Null` proof against the single global $y^*$) AND exhaustively verified against all $2^m$ dials for $m \le 16$.

---

### Strategy C — Spectral-Steering / Loopy Belief-Propagation Minority Beamformer (`BP-Steer`)

Run damped Sum-Product Loopy Belief Propagation on the factor graph of currently frozen local gates $\{G_0(x) = y^*_0, \dots, G_{t-1}(x) = y^*_{t-1}\}$ to estimate variable marginals $b_v \approx \Pr[x_v = 1 \mid \text{prefix}]$ and next-gate marginal $\hat{p}_t = \Pr[G_t(x) = 1 \mid \text{prefix}]$ in $O(m \cdot \text{iters})$ time, picking the estimated minority bit $y^*_t = \mathbf{1}[\hat{p}_t < 0.5]$.

**Exact Walsh / 1-Resilience Prediction for `BP-Steer`:**
- On **`Goldreich3`** ($f(a, b, c) = (-1)^{a \oplus bc}$), the degree-1 Walsh coefficient is $|\hat{f}(\{a\})| = \mathbf{1/2}$: conditioning $x_a \oplus x_b x_c = 0$ immediately biases $\Pr[x_a = 1] = 1/4$! Thus BP breaks symmetry on Step 1 and genuinely steers toward the true minority bit — strictly beating a random coin-flip string on minority accuracy, stall step $k^*$, and tight-stretch avoidance at $N = m + 1$!
- On **`Goldreich4`** ($f(a, b, c, d) = (-1)^{a \oplus b \oplus cd}$), the predicate is **1-resilient** (all degree-1 Walsh coefficients vanish: $\hat{f}(\{v\}) = 0$!). Consequently, the uniform marginal vector $b_v \equiv 0.5$ is an **exact paramagnetic fixed point of loopy BP**, so symmetric BP stalls at $\hat{p}_t = 0.500$ (indistinguishable from coin-flipping unless broken by higher-order/cavity correlations), AND even when `BP-Steer` finds an unprintable string $y^*$, it produces **no polynomial-time refutation certificate**.

*(Critical evaluation safeguard: because a random string trivially avoids $\operatorname{Im}(G)$ with probability $\ge 1 - 2^{m - N} > 99.9\%$ at $N \ge 2m$, we explicitly benchmark `BP-Steer` against BOTH `ExactGreedy` AND a `RandCoin` baseline at tight stretch $N = m + 1$ as well as $N/m \in \{2, 4, 8\}$, measuring true minority-bit accuracy and exact stall step $k^*_{\text{true}}$!)*

---

## 3. Compass Test (Anti-Natural-Proofs Check)

- **Strategies A & B (`Beam-Null`, `Split-Branch`):** **PASS THE COMPASS TEST!** Both are deterministic, certified Range Avoidance (`Avoid`) algorithms. By Korten's theorem ([`RangeAvoidanceDeepFloor.lean`](../RhoFloor/RangeAvoidanceDeepFloor.lean)), polynomial-time certified `Avoid` yields explicit circuit lower bounds without relying on any large/constructive property on truth tables.
- **`Goldreich3_CurveFit` (real toy `k1` / `Anom` / `Smooth` / `Affine` truth tables):** Serves as a direct empirical Compass Test on whether shallow curve-fitted Goldreich printers separate `k1` from `Anom`/`Smooth`/`RandSym` (expected: `Affine` collapses sharply in quadratic rank and fit accuracy, while `k1`, `Anom`, `Smooth`, and `RandSym` remain indistinguishable).

---

## 4. Quantitative Predictions & Explicit Eraser Kill Conditions

| Hypothesis / Mechanism | Sharp Quantitative Prediction | Explicit Eraser Kill Condition |
|---|---|---|
| **P8-1 (`Beam-Null` Sub-Quadratic Scaling)** | On `Goldreich3_Unif` & `Goldreich4_Unif` ($m = 10..64$), `Beam-Null` achieves `100%` certified avoidance at **$N^*(m) = \Theta(m^{3/2})$** (empirical exponent $\beta \in [1.35, 1.65]$), beating the $\binom{m}{2} + m$ linearization wall by **$4\times\text{–}6\times$ at $m = 64$**; on `Goldreich3_Local` ($w = 5$), stalls at pure linear stretch $N^* \le 5m$ ($\beta \approx 1.0$). | If `Beam-Null`'s empirical exponent on `Goldreich3_Unif`/`Goldreich4_Unif` stays $\beta \ge 1.85$, or if any certificate fails independent/exhaustive verification, **ERASE P8-1**. |
| **P8-2 (`SplitBranch_Adaptive` Linear-Stretch Collapse on `Goldreich3`)** | On `Goldreich3_Unif`, `Goldreich3_Hub`, `Goldreich3_Local`, and `Goldreich3_CurveFit`, `SplitBranch_Adaptive` (depth $\le 8$) achieves **`100%` certified avoidance at linear stretch $N/m \le 4$** all the way to **$m = 64$ ($2^{64}$ dials)** with empirical scaling $\beta \approx 1.0\text{–}1.2$ and median tree depth $\le 3$! | If `SplitBranch_Adaptive` fails to reach $\ge 90\%$ certified success at $N = 4m$ on `Goldreich3_Unif` at $m = 64$ (or scales superlinearly $\beta > 1.35$), **ERASE** linear-stretch `Goldreich3` collapse. |
| **P8-3 (`SplitBranch_Halve` Barrier-Breaking on `Goldreich4`, `Hub`, & `QuadDense_d2`)** | `SplitBranch_Halve` ($s \le 8$) **strictly breaks below $\binom{m}{2} + m$ on ALL 5 synthetic families including `QuadDense_d2`** (beating $D_2(m)$ by $\ge 15\%$ at $m = 64$ and $\ge 30\%$ at $m = 16$), crushes `Goldreich3_Hub` at $N/m \le 2$, and beats `Beam-Null` on `Goldreich4_Unif` through $m = 64$ (hitting `100%` at $N \le 8m$ vs. `Beam-Null` needing $> 8m$ at $m = 64$). | If `SplitBranch_Halve` fails to strictly beat $D_2(m)$ on `QuadDense_d2` or fails to beat `Beam-Null` on `Goldreich4_Unif` and `Goldreich3_Hub`, **ERASE** branch-halving advantage. |
| **P8-4 (`Goldreich4` Linear-Stretch Cliff)** | On `Goldreich4_Unif` at large $m = 48, 64$ and tight linear stretch $N = 2m$, **ALL** bounded-depth zero-enumeration certified solvers (`Baseline_AlgFreeze`, `BeamNull`, `SplitBranch_*` at $s_{\max} = 8$) fail (`< 50%` success), pinpointing the exact `Goldreich3` (0-resilient, unit-cascade) vs. `Goldreich4` (1-resilient, no unit-cascade) boundary! | If any bounded-$s$ solver achieves `100%` certified avoidance on `Goldreich4_Unif` at $N = 2m, m = 64$, revise the boundary upward (major positive surprise!). |
| **P8-5 (`BP-Steer` 1-Resilience Separation)** | At tight stretch $N = m + 1$ ($m = 10..16$), `BP-Steer` achieves **$> 70\%$ minority accuracy** and **strictly beats `RandCoin`** in avoidance rate and $k^*_{\text{true}}$ on `Goldreich3_*`, while collapsing to the **paramagnetic fixed point ($\approx 50\%$ accuracy, high tie rate)** on 1-resilient `Goldreich4_Unif` — and produces **0% standalone refutation certificates** where exact algebra fails. | If `BP-Steer` fails to beat `RandCoin` on `Goldreich3_Unif` at $N = m + 1$, or breaks the `Goldreich4_Unif` paramagnetic wall without extra search, record honestly and revise. |
| **P8-6 (`Goldreich3_CurveFit` Compass Check)** | Fitted `Goldreich3` printers on `Affine` exhibit higher accuracy and lower quadratic rank than curves, while `k1`, `Anom`, `Smooth`, and `RandSym` remain statistically indistinguishable. | If `k1` separates from `Anom`/`Smooth`/`RandSym` by $> 15\%$ in fit accuracy, quadratic rank, or stall step $k^*$, flag an immediate cryptographic signal. |
