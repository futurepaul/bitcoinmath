# Sketch 66 — Shattering Wave 40A's Barrier #2 Across All Constant Multiplicative Depths: First-Ever Linear $(2 + c_d) n$ Lower Bounds for `Mul_n`, Unconditional Size–Depth Tradeoff $d_{\mathrm{nl}}(C) \ge \Omega(\log(1/\varepsilon))$, & Five-Line MacWilliams Moment Knockout $\mathrm{MC}_{\deg \le 2}(\mathrm{Mul}_n) \ge 2.94954\,n$

- **Status:** `TRI-TRACK + BONUS KNOCKOUT BREAKTHROUGH — 100% KERNEL-VERIFIED LEAN 4 FORMALIZATION (3,604 LOC, 404 decls checked, 0 sorry, 0 native_decide, 0 bv_decide, 0 errors, 0 warnings, axioms ⊆ [propext, Classical.choice, Quot.sound])` *(All 3 tracks + the bonus MacWilliams Moment Daykin-GV knockout are proved algebraically with ZERO gap and machine-checked end-to-end in self-contained [`RhoFloor/MulMCBoundedDepthLinearFloor.lean`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean) importing ONLY Mathlib + `RhoFloor.MulMCSuperLogStarFloor`; companion reproducible Python suite in [`colab-mul-mc-const-depth-linear/`](colab-mul-mc-const-depth-linear/) produces compact zero-float [`results.json`](colab-mul-mc-const-depth-linear/results.json) = `21,871` bytes = `21.4 KB < 500 KB`, verified **`6/6 PASS`** by pure-stdlib zero-float [`verify_exact_witnesses.py`](colab-mul-mc-const-depth-linear/verify_exact_witnesses.py); full zero-gap proofs, exact integer/Fraction telemetry, theorem-to-Lean cross-reference, and verbatim build/axiom/verifier logs live in [`mul-mc-const-depth-linear-results.md`](mul-mc-const-depth-linear-results.md); ZERO modifications to `RhoFloor.lean`, `README.md`, `MAP.md`, or any pre-existing `.lean` file).*
- **Wave 42A Mission (Following Sketch 62 / Wave 40A):**
  Wave 40A (`RhoFloor/MulMCSuperLogStarFloor.lean`) proved unconditional $\mathrm{MC}(\mathrm{Mul}_n) \ge 2n + \tfrac{2}{\sqrt{3}}\sqrt{n} - O(1)$ and arbitrary-depth non-bilinear $\mathrm{MC}_{\deg \le 2}(\mathrm{Mul}_n) \ge 2.19169\,n - O(\log n)$, leaving Barrier #2: unrestricted $(2+\varepsilon)n$-gate circuits could still escape via $(2 - O(\varepsilon))n$ degree-$\ge 3$ cancellation gates. Wave 42A smashes Barrier #2 across **every constant multiplicative depth $d \ge 1$**, establishes a **brand-new unconditional size–multiplicative-depth tradeoff** for completely unrestricted circuits, and pushes the arbitrary-depth non-bilinear `deg ≤ 2` lower bound all the way from `2.19169 n` past Elias–Bassalygo (`2.2439 n`) and MRRW1 (`2.3508 n`) to **`2.94954 n` — matching the exact Gilbert–Varshamov random-code ceiling for Daykin codes!**

---

## 0. Executive Scorecard (Brutally Honest Verdicts)

| Track / Target | Wave 40A (Sketch 62) Baseline | **Wave 42A (Sketch 66) Verdict** | Exact Certified Result & Lean 4 Theorem | Brutally Honest Caveat / Remaining Barrier |
|---|---|---|---|---|
| **Track 1A: Random-Subcode Extraction + Elias–Bassalygo (`deg ≤ 2`)** | `2.19169 n` (Hamming `17/16`) | **PROVED & KERNEL-VERIFIED (`≥ 2.24390 n > 2.242 n`):** Clean `exists_high_distance_subcode` + Johnson + Elias–Bassalygo! | [`exists_high_distance_subcode`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L64), [`johnson_constant_weight_bound`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L260), [`elias_bassalygo_johnson_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L362), [`deg2_mc_elias_bassalygo_linear`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L683) (`92*n ≤ 41*m + 138*clog₂(m+1) + 184`). | Losing `2r` bits via random subcode extraction hurts small $n$ (`n ≤ 400`, where EB still trails `17/16`); superseded at all $n$ by Track 1C's direct MacWilliams Moment! |
| **Track 1B: Elementary Zero-Spectral MRRW1 (`deg ≤ 2`)** | Open (`≥ 2.353 n` target) | **PROVED & KERNEL-VERIFIED (`≥ 2.35 n`, rational `2.35088 n`):** Zero Krawtchouk roots, pure `ℚ` quadratic-shell sub-eigenfunction! | [`mrrw1_subeigenfunction_bound`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L951), [`quadShellFn_subeigenfunction`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1164), [`deg2_mc_mrrw1_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1384) (`47*n ≤ 20*m` for `n ≥ 10^9`, via `τ=1/23, L=2000, α=13/61, δ=8/27`). | Asymptotic threshold `N0 = 10^9` absorbs the `L = 2000` shell-width overhead; also superseded at all $n$ by Track 1C! |
| **Track 1C (BONUS KNOCKOUT): Five-Line MacWilliams Moment (`deg ≤ 2`) + Exact Small-$n$ Sharpness** | `2.19169 n`; `Mul_4 ≥ 9` only | **HITS EXACT DAYKIN-GV CEILING (`≥ 2.94954 n`, Lean `≥ 2.94915 n`) + PROVES `Mul_5 ≥ 11` SHARP!** Exact 5-line integer proof `5^m · 2^{2n+1} ≤ (3n+3) · 8^m`! | [`macwilliams_moment_integer_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1692), [`deg2_mc_macwilliams_moment_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1971), [`deg2_mc_macwilliams_linear`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1995) (`174*n ≤ 59*m + 87*(L+1)`), plus [`mul5_deg2_mc_ge_eleven`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2041) (`≥ 11`), [`mul6`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2058) (`≥ 13`), [`mul7`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2075) (`≥ 16`), [`mul8`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2092) (`≥ 19`). | **EXACT DAYKIN-CODE CEILING:** Matches random binary linear Daykin-code GV rate `R = 3 - log₂ 5` (achieved at `δ = 1/5`), AND exhaustive `[10,9]=0, [11,9]=11` proves `Mul_5 ≥ 11` is **exact & sharp** from Daykin counts `|C_{≤r}| ≤ 4^r` alone! Beating `2.94954 n` or `Mul_5 ≥ 12` requires structural Hankel constraints beyond weight counts. |
| **Track 2A: First-Ever Linear `(2 + c_d) n` Floor for ALL Constant Multiplicative Depths `d ≥ 1`** | Only `2n + Ω(√n)` for `d ≥ 2` | **PROVED FOR ALL `d ≥ 1` WITH ZERO SIDE CONDITIONS!** Coset cancellation (`α=3 → α=1`) + `5/4` MacWilliams cuts growth base `37^d → (33/8)^d = 4.125^d` (`19,391×` sharper at `d=5`!). | [`greedy_affine_layer1_kill`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2322), [`altRank_interlacing_subspace`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2405), [`restricted_layer_macwilliams_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3036), [`polyMulF2_master_size_multDepth_ineq`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3106) (`8^d(m+Δ) ≤ 33^d Δ`), [`polyMulF2_multDepth2_mc_linear_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3312) (`≥ 2.13319 n`), [`polyMulF2_const_multDepth_mc_linear_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3372). | `c_d = 2 / ((33/8)^d - 2)` decays exponentially as `4.125^{-d}`; finite-$n$ crossover beating `2n` occurs at `n=5 (d=1)`, `n=49 (d=2)`, `n=298 (d=3)`, `n=1556 (d=4)`, `n=7729 (d=5)`. |
| **Track 2B: Unconditional Unrestricted Size–Depth Tradeoff** | None | **PROVED FOR ALL UNRESTRICTED CIRCUITS:** `m ≤ (2 + ε) n ⟹ d_nl(C) ≥ Ω(log(1/ε))`; `m ≤ 2n + √n ⟹ d_nl(C) ≥ (5/21) log₂ n`; `m = 2n + o(n) ⟹ d_nl(C) = ω(1)`! | [`polyMulF2_unrestricted_size_multDepth_tradeoff`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3484) (`(2n)^10 ≤ 2^{21 d} Δ^10`), [`polyMulF2_sqrt_slack_log_depth`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3522) (`n^5 ≤ 2^{21 d}`), [`polyMulF2_sublinear_slack_unbounded_depth`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3565). | Allows `m = 2n + O(1)` at logarithmic depth `d_nl(C) = Θ(log n)` — which is precisely where `deg ≤ 3` branching cancellation lives! |
| **Track 2C: Honest `deg ≤ 3` Unbounded-Depth Probe** | Open question | **SEPARATED HONESTLY:** Constant-depth `deg ≤ 3` obeys `(2+c_d) n`, **BUT** unbounded-depth `deg ≤ 3` admits explicit cancellation trees with `m_1 = m_low = 1`! | Exact GF(2) ANF witnesses verified in `exp2` + `verify_exact_witnesses.py` Check 6: chains `D=2..6` (`m_1 = m_low = 1`, all wires `deg ≤ 3`) and branching tree (`D=4, fanout=3, 53 gates, 27 independent quadratic outputs`). | **Honest Remaining Wall:** Because `h_0 = q · b`, `h_r = (q + a_r) · b` (both exact ANF `deg 3`) cancel to `h_0 + h_r = a_r · b` (`deg 2`), depth `D = Θ(log n)` generates `Ω(n)` fresh rank-2 quadratics from `m_1 = 1` seed gate while keeping every wire `deg ≤ 3`. Closing unbounded-depth `deg ≤ 3` needs a degree-3 syzygy invariant beyond layer-peeling. |

---

## 1. Track 1 — From `2.19169 n` to the Exact Daykin-GV Ceiling `2.94954 n` (`deg ≤ 2`)

Wave 40A proved that any arbitrary-depth non-bilinear `deg ≤ 2` circuit of size $m$ computing $\mathrm{Mul}_n$ yields a binary linear code $\mathcal{C} \le \mathbb{F}_2^m$ of dimension $k \ge 2n - 1$ satisfying Daykin's cumulative weight-spectrum bound:
$$\bigl|\mathcal{C}_{\le r}\bigr| := \bigl|\{v \in \mathcal{C} : \mathrm{wt}(v) \le r\}\bigr| \;\le\; 4^r \qquad (\forall\, r < n).$$

We attack this coding problem at **three escalating levels**, all 100% formalized in Lean 4:

### 1.1 Track 1A — Random-Subcode Extraction + Johnson + Elias–Bassalygo (`≥ 2.24390 n`)
1. **Distance Extraction (`exists_high_distance_subcode`, [`L64`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L64)):** Whenever a binary linear code $\mathcal{C} \le \mathbb{F}_2^m$ has fewer than $2^s$ nonzero codewords of weight $\le r$, averaging the bad-codeword count over all linear maps $\phi : \mathcal{C} \to \mathbb{F}_2^s$ (`Finset.card_mul_le` double counting, zero probability theory!) yields a subcode $\mathcal{C}' = \ker \phi \le \mathcal{C}$ of codimension $\le s$ and minimum distance $d(\mathcal{C}') \ge r + 1$. With Daykin's $|\mathcal{C}_{\le r} \setminus \{0\}| \le 4^r - 1 < 2^{2r}$, we take $s = 2r$.
2. **Johnson + Elias–Bassalygo (`johnson_constant_weight_bound` [`L260`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L260), `elias_bassalygo_johnson_floor` [`L362`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L362)):** Double-counting pairs in $S \subseteq \binom{[m]}{w}$ via Cauchy–Schwarz (`sq_sum_le_card_mul_sum_sq`) proves $|S| \le \frac{m d}{m d - 2 w(m - w)} \le m d$ whenever $2 w(m - w) < m d$. Averaging translates of the weight-$w$ sphere over $\mathbb{F}_2^m$ gives $|\mathcal{C}'| \binom{m}{w} \le m d \cdot 2^m$.
3. **Pure-Integer Evaluation (`deg2_mc_elias_bassalygo_linear`, [`L683`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L683)):** Choosing $w = \lfloor m / 10 \rfloor$, $r = \lfloor 9m / 50 \rfloor$ (so $2 w(m-w) \le \tfrac{9}{50} m^2 < m(r+1)$) and combining with the binomial mode bound $10^m \le (m+1)\binom{m}{w} 9^{m-w}$ and the exact integer certificate $(2^{68} \cdot 9^{45})^{23} \le (10^{50})^{23} \cdot 2^{1025}$ proves:
   $$\mathbf{92\,n \;\le\; 41\,m + 138\,\lceil \log_2(m+1) \rceil + 184 \quad\Longrightarrow\quad \mathrm{MC}_{\deg \le 2}(\mathrm{Mul}_n) \;\ge\; \frac{92}{41}\,n - O(\log n) \;\approx\; 2.24390\,n!}$$

### 1.2 Track 1B — Elementary Zero-Spectral-Theory MRRW1 (`≥ 2.35 n`, Rational `2.35088 n`)
Avoiding orthogonal polynomials, Krawtchouk roots, and spectral theory completely, we formalize the Samorodnitsky–Navon adjacency sub-eigenfunction method directly over $\mathbb{Q}$:
1. **Master Sub-Eigenfunction Bound (`mrrw1_subeigenfunction_bound`, [`L951`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L951)):** For ANY non-negative test function $f : \mathbb{F}_2^m \to \mathbb{Q}_{\ge 0}$ supported on $B(0, t)$ with $f \not\equiv 0$ and hypercube adjacency operator $(Af)(x) = \sum_i f(x + e_i) \ge \lambda f(x)$ pointwise, character orthogonality on the subcode $\mathcal{C}'$ (distance $\ge d$) and Cauchy–Schwarz on $\sum_{c \in \mathcal{C}'} \widehat{f}(c)^2$ directly prove:
   $$\mathbf{2^{\dim \mathcal{C}'} \cdot \bigl(\lambda - (m - 2d)\bigr) \;\le\; 2d \cdot \bigl|B(0, t)\bigr|.}$$
2. **Quadratic-Shell Sub-Eigenfunction (`quadShellFn_subeigenfunction`, [`L1164`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1164)):** Setting $f(x) := \alpha^{|x|} \cdot j \cdot (L + 1 - j)$ for $j = |x| - (t - L) \in \{1, \dots, L\}$ (zero elsewhere) leverages the exact discrete concavity identity $\psi(j-1) + \psi(j+1) = 2\psi(j) - 2 \ge (2 - 2/L)\psi(j)$ to yield $\lambda = (2 - 2/L)\mu$ whenever $\mu \alpha \le t - L$ and $\mu \le (m - t)\alpha$!
3. **Pure-Rational Evaluation (`deg2_mc_mrrw1_floor`, [`L1384`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1384)):** With $\tau = 1/23$, $L = 2000$, $\alpha = 13/61$, $\mu = \tfrac{286}{1403} m$, $\delta = 8/27$, and the 3-step factored exact integer certificate $23^{368} \le 2^{95} \cdot 22^{352}$ (`pow_23_368_le`, [`L1355`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1355)), we obtain $R \le \tfrac{8453}{9936} = 0.850745$ (`2/R = 19872/8453 ≈ 2.35088`), certified in Lean 4 as:
   $$\mathbf{\forall\, n \ge 10^9,\qquad 47\,n \;\le\; 20\,\mathrm{MC}_{\deg \le 2}(\mathrm{Mul}_n) \quad\text{i.e.,}\quad \mathrm{MC}_{\deg \le 2}(\mathrm{Mul}_n) \;\ge\; 2.35\,n!}$$

### 1.3 Track 1C (BONUS KNOCKOUT) — The Five-Line MacWilliams Moment (`≥ 2.94954 n`, Matching Exact Daykin-GV Ceiling!)
Why did Tracks 1A & 1B stop at `2.2439 n` and `2.3508 n`? Because extracting a high-distance subcode $\mathcal{C}'$ discards $2r$ full dimensions! Instead, apply **MacWilliams duality directly to the full Daykin code $\mathcal{C}$ at the optimal dual weight $(5, 3)$**:

> **Theorem 66.1 (Five-Line MacWilliams Moment — [`macwilliams_moment_integer_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1692), [`deg2_mc_macwilliams_moment_floor`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1971)):**
> For ANY binary linear code $\mathcal{C} \le \mathbb{F}_2^m$, coordinate-wise factoring gives $\sum_{e \in \mathbb{F}_2^m} (-1)^{\langle c, e\rangle} 3^{|e|} 5^{m - |e|} = 2^m \cdot 4^{m - |c|}$. Summing over $c \in \mathcal{C}$ and dropping every $e \ne 0$ term by character orthogonality ($\sum_{c \in \mathcal{C}} (-1)^{\langle c, e\rangle} \ge 0$, equal to $|\mathcal{C}|$ at $e = 0$) yields in **five lines**:
> $$\mathbf{5^m \cdot |\mathcal{C}| \;\le\; 2^m \sum_{c \in \mathcal{C}} 4^{m - |c|}!}$$
> Applying exact integer Abel summation over Daykin's cumulative bounds $|\mathcal{C}_{\le r}| \le 4^r$ ($0 \le r < n$) plus the trivial tail bound $|c| \ge n \implies 4^{m-|c|} \le 4^{m-n}$ (`abel_sum_daykin_weight_bound`, [`L1741`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1741)) yields the exact, zero-float integer floor for **ALL $n \ge 1$**:
> $$\mathbf{5^m \cdot 2^{2n + 1} \;\le\; (3n + 3) \cdot 8^m \quad\Longrightarrow\quad \mathrm{MC}_{\deg \le 2}(\mathrm{Mul}_n) \;\ge\; \frac{2}{3 - \log_2 5}\,n - O(\log n) \;\approx\; 2.94954\,n!}$$
> Clearing exponents with the exact integer certificate $2^{202} \le 5^{87}$ (`deg2_mc_macwilliams_linear`, [`L1995`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L1995)):
> $$\mathbf{174\,n \;\le\; 59\,m + 87\,\bigl(\lceil \log_2(n+1) \rceil + 1\bigr) \quad\text{i.e.,}\quad m \;\ge\; \frac{174}{59}\,n - O(\log n) \;\approx\; 2.94915\,n!}$$

**Why `2.94954 n` is the EXACT asymptotic ceiling of Daykin weight-spectrum bounds:** A random binary linear code $\mathcal{C} \le \mathbb{F}_2^m$ of rate $R$ has expected weight-$\le \delta m$ count $\approx 2^{(R - 1 + H(\delta)) m}$, which stays $\le 4^{\delta m} = 2^{2\delta m}$ for all $\delta \in [0, 1/2]$ iff $R \le \min_{\delta \in [0, 1/2]} (1 - H(\delta) + 2\delta)$. Differentiating gives $\log_2\!\frac{1-\delta}{\delta} = 2 \iff \delta^* = 1/5$, with minimum rate $R_{\mathrm{GV}} = 1 - H(1/5) + 2/5 = 3 - \log_2 5 \approx 0.678072$ — so $\frac{2}{R_{\mathrm{GV}}} = \frac{2}{3 - \log_2 5} \approx 2.94954$ is **IDENTICAL** to our 5-line MacWilliams Moment! **NO Delsarte LP, NO higher-order MRRW, and NO coding bound using only $|\mathcal{C}_{\le r}| \le 4^r$ can ever beat `2.94954 n`!**

### 1.4 Exact Small-$n$ `deg ≤ 2` Floors & Sharpness of `Mul_5 ≥ 11`

| $n$ | Wave 40A `17/16` | Track 1A EB (`10/9`) | **Track 1C MacWilliams `5/4`** (Lean 4) | **Daykin–Delsarte Exact Rational LP** (`verify_exact_witnesses.py`) | Exhaustive Binary Daykin Code Verdict |
|---:|---:|---:|---:|---:|---|
| `4` | `7` | `7` | `8` | **`9`** (`ub=122 < 128`, `den=1000`) | `[8,7]=0` (Wave 40A Lean); `[9,7]=22` valid (`(0,3,3,3)`) → **`9` SHARP** |
| `5` | `9` | `9` | **`11`** ([`L2041`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2041)) | **`11`** (`ub=423 < 512`, `den=100`) | `[10,9]=0`; `[11,9]=11` valid (`(0,4,4,3)`, `A=[1,0,15,48,74,112]`) → **`11` SHARP** |
| `6` | `11` | `11` | **`13`** ([`L2058`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2058)) | **`14`** (`ub=1656 < 2048`, `den=1000`) | `13` Lean-certified; `14` exact-Fraction LP certified |
| `7` | `13` | `13` | **`16`** ([`L2075`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2075)) | **`17`** (`ub=7415 < 8192`, `den=1000`) | `16` Lean-certified; `17` exact-Fraction LP certified |
| `8` | `15` | `15` | **`19`** ([`L2092`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2092)) | **`20`** (`ub=32358 < 32768`, `den=10000`) | `19` Lean-certified; `20` exact-Fraction LP certified |
| `9` | `17` | `17` | **`21`** | **`22`** (`ub=90707 < 131072`, `den=10000`) | — |
| `10` | `19` | `19` | **`24`** | **`25`** (`ub=385976 < 524288`, `den=10000`) | — |
| `15` | `29` | `29` | **`38`** | **`40`** (`ub=507796985 < 536870912`, `den=10^8`) | — |
| `100` | `210` | `201` | **`285`** | — | `2.85 n` already at `n = 100`! |
| `1000` | `2,179` | `2,208` | **`2,934`** | — | `2.934 n` at `n = 1,000`! |
| `10000` | `21,901` | `22,399` | **`29,475`** | — | `2.9475 n` approaching exact GV `2.94954 n`! |

---

## 2. Track 2 — First-Ever Linear $(2 + c_d) n$ Lower Bound for ALL Constant Multiplicative Depths $d \ge 1$ & Unrestricted Size–Depth Tradeoff

### 2.1 The Three-Ingredient Layer-Peeling Breakthrough (`B = 37^d → 4.125^d`)
Let $C$ be **ANY** unrestricted non-bilinear `AND/XOR/1` circuit (`MCCircuit (n + n) (n + n - 1)`) computing $\mathrm{Mul}_n$ with $m = C.\mathrm{mcSize}$ gates and multiplicative depth $d_{\mathrm{nl}}(C) \le d$ (`mcCircuit_multDepth`, [`L2132`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2132)). Let $m_j$ be the number of `AND` gates at multiplicative layer $j$, and $S_j := \sum_{i=1}^j m_i$ (with $S_0 = 0, S_d = m$).

Three synergistic breakthroughs turn naive layer-peeling (`B = 37`) into a laser-sharp **`B = 33/8 = 4.125`** recursion (**`19,391×` sharper** at $d = 5$!):

1. **Linear-Subspace Layer Annihilation (`greedy_affine_layer1_kill`, [`L2322`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2322)):**
   Given a linear subspace $V_j \le \mathbb{F}_2^{2n}$ of codimension $t_j \le S_j$ on which every wire of depth $\le j$ is affine, each layer-$(j+1)$ gate $g$ restricts on $V_j$ to $(\ell_g(x) + c_g) \cdot v_g(x)$ with $\ell_g : V_j \to \mathbb{F}_2$ linear and $v_g$ affine. Setting $V_{j+1} := \bigcap_{g \in \text{Layer } j+1} \ker(\ell_g)$ (killing the **linear part** $\ell_g = 0$, NOT the affine function!) keeps $0 \in V_{j+1}$ automatically non-empty with $\mathrm{codim}(V_{j+1}) \le t_j + m_{j+1} \le S_{j+1}$, and collapses every layer-$(j+1)$ gate on $V_{j+1}$ to the affine function $c_g \cdot v_g|_{V_{j+1}}$!
2. **Exact Coset-Cancellation Restricted Hankel Code (`α = 3 → α = 1`, `altRank_interlacing_subspace` [`L2405`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2405) + `restricted_layer_hankel_code` [`L2517`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L2517)):**
   On $V_j$ ($\mathrm{codim}(V_j) = t_j < n$), every layer-$(j+1)$ gate is a product of two affine forms on $V_j$, hence has alternating polar rank $\le 2$ on $V_j$. Quotienting the $(2n-1)$ output quadratics by the $m - S_{j+1}$ higher-layer gates (depth $> j+1$) gives a subspace $M_0 \le \mathbb{F}_2^{2n-1}$ of dimension $\ge (2n-1) - (m - S_{j+1})$. Let $\mathcal{K}_j := \{u \in M_0 : q_u|_{V_j} \in \mathrm{Aff}(V_j)\}$ ($\kappa_j := \dim \mathcal{K}_j$) and choose a complement $M_1$ ($M_0 = M_1 \oplus \mathcal{K}_j$). Then encoding $M_1$ into the $m_{j+1}$ layer-$(j+1)$ gates is **injective**, producing a binary linear code $\mathcal{C}_{j+1} \le \mathbb{F}_2^{m_{j+1}}$ of dimension $\dim \mathcal{C}_{j+1} = \dim M_0 - \kappa_j$.
   - **The Exact Coset Cancellation Miracle:** For every $u_1 \in M_1$ with $\mathrm{wt}(\mathrm{enc}(u_1)) \le r$ and **every** $k \in \mathcal{K}_j$, the quadratic $q_{u_1 + k}|_{V_j} \equiv q_{u_1}|_{V_j} \pmod{\mathrm{Aff}(V_j)}$ has restricted alternating rank $\le 2r$. By **alternating-rank interlacing** (`altRank_interlacing_subspace`), the unrestricted alternating rank satisfies $\mathrm{altRank}(q_{u_1 + k}) \le 2r + 2 t_j$, so its Hankel rank satisfies $\mathrm{rk}(H_n(u_1 + k)) \le r + t_j$! Since the $2^{\kappa_j}$ coset translates $u_1 + k$ are ALL distinct in $\mathbb{F}_2^{2n-1}$:
     $$\mathbf{\bigl|\mathcal{C}_{j+1}(\le r)\bigr| \cdot 2^{\kappa_j} \;\le\; \bigl|\mathcal{H}_n(\le r + t_j)\bigr| \;=\; 4^{r + t_j} \qquad (\forall\, r + t_j < n)!}$$
   - Inside MacWilliams Moment (`restricted_layer_macwilliams_floor`, [`L3036`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3036)), the factor **$2^{\kappa_j}$ cancels IDENTICALLY** against the $-\kappa_j$ dimension loss:
     $$\mathbf{5^{m_{j+1}} \cdot 2^{2n + 1} \;\le\; (3n + 3) \cdot 4^{m_{j+1}} \cdot 2^{m + S_j} \qquad (\text{since } 4^{t_j} \cdot 2^{m - S_{j+1}} \cdot 2^{m_{j+1}} = 2^{m + 2 t_j - S_j} \le 2^{m + S_j})!}$$
   - Notice the exponent of $S_j$ dropped from **$3 S_j$** (naive) and **$2 S_j$** (Hankel interlacing without coset cancellation) all the way down to **$1 \cdot S_j$** (`α = 1`)!!
3. **Zero-Side-Condition Master Inequality (`polyMulF2_master_size_multDepth_ineq`, [`L3106`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3106)):**
   Using $2^8 \cdot 4^{25} \le 5^{25}$ (`8/25 = 0.32 ≤ log₂(5/4) ≈ 0.321928`), each layer step gives:
   $$8\, m_{j+1} \;\le\; 25\,(S_j + \Delta) \quad\Longrightarrow\quad 8\,(S_{j+1} + \Delta) \;\le\; 33\,(S_j + \Delta),$$
   where $\Delta := (m - (2n - 1)) + \lceil \log_2(n + 1) \rceil$. Because $m \ge 3n$ makes the theorem hold trivially, and $m < 3n$ forces $S_j < n$ at every $j < d$ by contradiction with $8^d(m + \Delta) > 33^d \Delta$ (using $m \ge 2n - 1$ from [`mc_polyMulF2Sym_ge_2n_sub_1`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3074)), induction on $j = 0, \dots, d$ proves **for EVERY $n \ge 1$, EVERY $d \ge 1$, and EVERY unrestricted circuit $C$ with $d_{\mathrm{nl}}(C) \le d$ — with ZERO side conditions**:
   $$\mathbf{8^d \cdot (m + \Delta) \;\le\; 33^d \cdot \Delta \qquad \bigl(\Delta = m - (2n - 1) + \lceil \log_2(n + 1) \rceil\bigr)!}$$

### 2.2 Exact Constant-Depth Slope Comparison Table Across All 7 Certified Engines (`c_d` in `MC_{d}(Mul_n) ≥ (2 + c_d) n - O(log n)`)

With step growth factor $B = 1 + \alpha / \gamma$ and $c_d = \frac{2\alpha}{B^d - 1 - \alpha}$ (every single rational $\gamma$ verified by an exact integer power inequality in `results.json` & `verify_exact_witnesses.py` Check 4):

| Coding Engine | $\alpha$ | Certified $\gamma$ | Integer Certificate | Step Base $B$ | $c_1$ ($d=1$) | $c_2$ ($d=2$) | $c_3$ ($d=3$) | $c_4$ ($d=4$) | $c_5$ ($d=5$) |
|---|---:|---|---|---:|---:|---:|---:|---:|---:|
| Naive `17/16` (`α=3`) | `3` | `1/12` | `2 · 16^12 ≤ 17^12` | `37` | `0.181818` | `0.004396` | `0.000118` | `3.20e-6` | `8.65e-8` |
| Hankel `17/16` (`α=2`) | `2` | `1/12` | `2 · 16^12 ≤ 17^12` | `25` | `0.181818` | `0.006431` | `0.000256` | `1.02e-5` | `4.10e-7` |
| Coset `17/16` (`α=1`) | `1` | `2/23` | `4 · 16^23 ≤ 17^23` | `12.5` | `0.190476` | `0.012966` | `0.001025` | `8.19e-5` | `6.55e-6` |
| Coset EB (`α=1`) | `1` | `5/46` | `(2^68·9^45)^23 ≤ (10^50)^23·2^1025` | `10.2` | `0.243902` | `0.019600` | `0.001888` | `1.85e-4` | `1.81e-5` |
| Coset MRRW1 (`α=1`) | `1` | `1483/9936` | `23^368 ≤ 2^95·22^352` | `7.700` | `0.350881` | `0.034911` | `0.004400` | `5.69e-4` | `7.39e-5` |
| **Coset MacWilliams `5/4` (Lean `33/8`)** | **`1`** | **`8/25`** | **`2^8 · 4^25 ≤ 5^25`** | **`4.125`** | **`0.941176`** | **`0.133195`** | **`0.029330`** | **`0.006956`** | **`0.001677`** |
| **Coset MacWilliams `5/4` (Sharp `115/28`)** | **`1`** | **`28/87`** | **`2^28 · 4^87 ≤ 5^87`** | **`4.107`** | **`0.949153`** | **`0.134511`** | **`0.029726`** | **`0.007078`** | **`0.001714`** |

**Gain at $d = 5$:** Our coset-cancelled MacWilliams `5/4` engine improves $c_5$ over naive `17/16` (`α = 3`) by a factor of **`19,391×`** (`0.001677` vs `8.65e-8`)!

### 2.3 Exact Lean-Certified Constant-Depth Headlines & Finite-$n$ Milestones

- **Multiplicative Depth $d \le 2$ (`polyMulF2_multDepth2_mc_linear_floor`, [`L3312`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3312)):**
  $$\mathbf{2050\,n \;\le\; 961\,m + 1025\,\bigl(\lceil \log_2(n+1) \rceil + 1\bigr) \quad\Longrightarrow\quad \mathrm{MC}_{d_{\mathrm{nl}} \le 2}(\mathrm{Mul}_n) \;\ge\; 2.13319\,n - O(\log n)!}$$
  Explicit concrete corollary (`polyMulF2_multDepth2_mc_ge_213_div_100`, [`L3339`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3339)): **$\forall\, n \ge 5000,\; \mathrm{MC}_{d_{\mathrm{nl}} \le 2}(\mathrm{Mul}_n) \ge 2.13\,n$** (`213 * n ≤ 100 * m`)!
- **All Constant Depths $d \ge 1$ (`polyMulF2_const_multDepth_mc_linear_floor`, [`L3372`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3372)):**
  $$\mathbf{2\,(33^d - 8^d)\,n \;\le\; (33^d - 2 \cdot 8^d)\,m + (33^d - 8^d)\,\bigl(\lceil \log_2(n+1) \rceil + 1\bigr),}$$
  and pure-linear asymptotic form (`polyMulF2_const_multDepth_mc_linear_floor_asymptotic`, [`L3425`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3425)): for every fixed $d \ge 1$, there exists $N_0(d)$ such that for ALL $n \ge N_0(d)$, **$\mathbf{(2 \cdot 33^d - 3 \cdot 8^d) n \le (33^d - 2 \cdot 8^d) m}$**!

**Exact Integer Finite-$n$ Constant-Depth Floors (`5/4` MacWilliams recursion, verified tight in `verify_exact_witnesses.py` Check 4):**

| Depth $d$ | First $n$ beating $2n$ (`MC ≥ 2n+1`) | $n = 50$ | $n = 100$ | $n = 200$ | $n = 500$ | $n = 1{,}000$ | $n = 5{,}000$ | $n = 10{,}000$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`1`** | **`5`** (`≥ 11`) | `139` (`+39`) | `285` (`+85`) | `578` (`+178`) | `1,461` (`+461`) | `2,934` (`+934`) | `14,729` (`+4,729`) | `29,475` (`+9,475`) |
| **`2`** | **`49`** (`≥ 99`) | `101` (`+1`) | `206` (`+6`) | `419` (`+19`) | `1,058` (`+58`) | `2,124` (`+124`) | `10,660` (`+660`) | `21,332` (`+1,332`) |
| **`3`** | **`298`** (`≥ 597`) | `99` | `199` | `399` | `1,006` (`+6`) | `2,020` (`+20`) | `10,136` (`+136`) | `20,284` (`+284`) |
| **`4`** | **`1,556`** (`≥ 3,113`) | `99` | `199` | `399` | `999` | `1,999` | `10,023` (`+23`) | `20,057` (`+57`) |
| **`5`** | **`7,729`** (`≥ 15,459`) | `99` | `199` | `399` | `999` | `1,999` | `9,999` | `20,004` (`+4`) |

### 2.4 Unconditional Unrestricted Size–Multiplicative-Depth Tradeoff
Using the exact integer certificate $33^{10} \le 2^{21} \cdot 8^{10}$ (`33/8 = 4.125 < 2^{2.1}`), our master inequality $8^d(m + \Delta) \le 33^d \Delta$ yields **completely unconditional tradeoffs for ALL unrestricted `AND/XOR/1` circuits**:

1. **General Tradeoff (`polyMulF2_unrestricted_size_multDepth_tradeoff`, [`L3484`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3484)):**
   $$\mathbf{(2n)^{10} \;\le\; 2^{21\,d_{\mathrm{nl}}(C)} \cdot \Delta^{10} \quad\Longrightarrow\quad d_{\mathrm{nl}}(C) \;\ge\; \frac{10}{21}\log_2\!\left(\frac{2n}{\Delta}\right) \;=\; \Omega\!\left(\log \frac{1}{\varepsilon}\right) \;\;\text{when } m \le (2 + \varepsilon) n!}$$
2. **$\sqrt{n}$-Slack Logarithmic Depth Floor (`polyMulF2_sqrt_slack_log_depth`, [`L3522`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3522)):**
   For EVERY $n \ge 64$, ANY unrestricted circuit with $m \le 2n + \lfloor \sqrt{n} \rfloor$ satisfies **`n^5 ≤ 2^{21 d}`**, i.e., **$\mathbf{d_{\mathrm{nl}}(C) \ge \tfrac{5}{21}\log_2 n}$**! (Concrete exact milestones: $n = 64 \implies d \ge 2$; $n = 1{,}024 \implies d \ge 3$; $n = 65{,}536 \implies d \ge 5$; $n = 10^6 \implies d \ge 6$; $n = 10^9 \implies d \ge 8$; $n = 10^{12} \implies d \ge 11$.)
3. **Sublinear Slack Forces Unbounded Depth (`polyMulF2_sublinear_slack_unbounded_depth`, [`L3565`](../RhoFloor/MulMCBoundedDepthLinearFloor.lean#L3565)):**
   Any circuit family computing $\mathrm{Mul}_n$ with $2n + o(n)$ `AND` gates MUST have $d_{\mathrm{nl}}(C_n) \to \infty$!

---

## 3. Brutally Honest Verdict on `deg ≤ 3` Unbounded-Depth Circuits & Remaining Structural Wall

Does Track 2's layer-peeling or Wave 40A's `m_low`-coding prove $(2 + c) n$ for **unbounded-depth** `deg ≤ 3` circuits? **NO — and we exhibit explicit, exact GF(2) ANF counterexample circuits showing why!**

- **Constant-Depth `deg ≤ 3` Circuits:** Automatically obey our unconditional linear $(2 + c_d) n$ lower bound (`polyMulF2_const_multDepth_mc_linear_floor`), because they are a subset of constant-depth circuits.
- **Unbounded-Depth `deg ≤ 3` Cancellation Trees (`exp2` + `verify_exact_witnesses.py` Check 6):**
  Start with a **single** Layer-1 seed gate $q^{(1)} = x_0 x_1$ ($m_1 = m_{\mathrm{low}} = 1$). At every layer $j = 2, \dots, D$, for each current degree-2 wire $q$, introduce a fresh linear form $b$ and `fanout` fresh linear forms $a_1, \dots, a_k$, and compute $(k + 1)$ gates of **exact ANF degree `3`**:
  $$h_0 := q \cdot b, \qquad h_r := (q + a_r) \cdot b \quad (r = 1, \dots, k).$$
  Every single gate has exact ANF degree `3`, yet their XORs $h_0 + h_r = a_r \cdot b$ cancel the degree-3 term $q \cdot b$ identically to produce **$k$ brand-new linearly independent degree-2 wires**!
  - **Verified Chains (`D = 2..6`):** `m_1 = m_low = 1`, `max_wire_anf_deg = 3`, `total_gates = 2D - 1`, `D` linearly independent quadratic outputs.
  - **Verified Branching Tree (`D = 4, fanout = 3`):** `54` variables, `53` total gates, **`m_1 = m_low = 1`**, `m_hi = 52`, `max_wire_anf_deg = 3`, layer sizes `[1, 4, 12, 36]`, producing **`27 = 3^3` linearly independent quadratic outputs** at layer 4!
- **The Honest Structural Takeaway:** Because branching cancellation multiplies the number of active degree-2 wires by `fanout` at each layer while keeping every wire at ANF degree $\le 3$ and $m_1 = m_{\mathrm{low}} = 1$, at logarithmic depth $D = \Theta(\log n)$ a `deg ≤ 3` circuit can escape EVERY constant-depth layer-peeling recursion (`B^D` overtakes `n` at $D = \log_B n$). Breaking $(2 + c) n$ for **unbounded-depth `deg ≤ 3`** (or fully unrestricted `AND/XOR/1`) circuits therefore requires a **genuinely degree-3 syzygy invariant** — specifically exploiting the algebraic fact that degree-3 cancellation $h_0 + h_r = a_r \cdot b$ forces shared linear factors $b$ (bounding the rank/Hankel structure of the *cancelled* degree-2 span across all layers simultaneously, rather than peeling layer by layer).
