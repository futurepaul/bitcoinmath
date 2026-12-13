# Sketch 13 — Turning On the Lights Inside a Tiny Dark Room *(Exact SAT / CP-SAT Circuit Synthesis: `MC`, `B_2`, Depth-2 `TC⁰` & The `n = p` Silicon Crossover)*

- **Status:** `TESTED` (Ephemeral Google Colab 8-vCPU `AMD EPYC 7B12` CPU Synthesis Suite in [`colab-sat-xray/sat_circuit_xray.py`](colab-sat-xray/sat_circuit_xray.py), `0.07 CU` spent, session terminated & verified `0` active; complete exact tables, optimal circuit blueprints, crossover calculations, & Compass/Loophole verdicts in [`sat-xray-results.md`](sat-xray-results.md))
- **Target Barrier:** Replacing noisy gradient descent (which hits the `2 - √2 > 0.585` continuous-path mountain-pass & `CSQ` barrier in `GradientWindingFloor.lean` even on anomalous $n = p$ curves!) with **exact SAT (`CaDiCaL195`) and CP-SAT (`OR-Tools`) circuit synthesis** on tiny matched-order curves (`b = 4..6`, `n = 7..61`) to inspect the **mathematically proven minimum circuits** (`UNSAT` at $k - 1$, verified `SAT` blueprint at $k$) in three core `RhoFloor` models: Multiplicative Complexity (`MC`), general binary circuits (`B_2`), and depth-2 threshold circuits (`MAJ_s / OR_s / XOR_s ∘ LTF`, **Minimal Unsolved Smuggler #2**).
- **Origin:** Direct follow-up to Sketch 12 ([`12-vibrating-wire-and-red-gear.md`](12-vibrating-wire-and-red-gear.md)), `LayerSliceMCFloor.lean`, `TC0FunnelFloor.lean`, `MAJ3SlabPush.lean`, and `GradientWindingFloor.lean` — asking whether *exact* optimization inside tiny dark rooms already reveals a structural split between `secp` ($n \neq p$), Anomalous ($n = p$, Smart's attack loophole), Single-Clock (`aff_shift` / `aff_full`), and Haar-random permutations (`rand_perm` / `rand_sym`), and pinpointing the exact silicon bitwidth $b^*$ where Smart's $p$-adic lift breaks away from brute force.

---

## 1. Intuition

Every neural / differentiable-circuit probe in Sketches 06, 11, and 12 searched inside a **dark room** by gradient descent — and as `GradientWindingFloor.lean` (`anomalous_same_csq_barrier`) proved, gradient descent gets stuck behind the $2 - \sqrt{2}$ mountain pass even on **anomalous one-clock curves ($n = p$)** where a polynomial-time $p$-adic lifting circuit (`Smart 1999`) unconditionally exists!

So what happens if we **turn on the lights** inside tiny $b \in \{4, 5, 6\}$-bit dark rooms (`|domain| ≤ 64`) using **exact SAT / CP-SAT solvers** that do not use gradients at all and return **mathematically certified global optima** (`UNSAT` at size $k - 1$, explicit verified blueprint at size $k$)?

1. **X-Ray 1 — Exact Multiplicative Complexity (`MC` = Minimum `AND` Gates, Unlimited Free `XOR`):**
   Using Stoffelen / Boyar–Peralta SAT synthesis (`CaDiCaL195`), we find the literal smallest number of `AND` gates for both curve membership `isValidSecpX(x)` ($b = 4, 5, 6$) and compressed-key inversion `lsb(k)` (`(x_bits, y_sign) → lsb(k)` across matched prime orders $n \in \{7, 11, 13, 19, 23, 29, 31, 37, 43, 61\}$), in **both** in-curve-only (`don't-care` off-curve) and total-Boolean (`0` off-curve) regimes. We dissect each optimal blueprint: `AND`-depth, `XOR` fan-in, whether `y_sign` enters purely linearly (`f(x, y_sign) = g(x) ⊕ y_sign` in-curve) or nonlinearly (`valid(x) ∧ (g(x) ⊕ y_sign)` total), and whether exact `MC` strictly beats the algebraic-degree floor `f2Degree - 1` from `LayerSliceMCFloor.lean`.
2. **X-Ray 2 — Exact Minimum General `B_2` Size & Mandatory `XOR` Recruitment:**
   Using Knuth / Kojevnikov–Kulikov–Yaroslavtsev `B_2` DAG SAT synthesis with sound co-lex symmetry breaking, we prove exact minimum `B_2` gate counts AND test whether `0` `XOR`/`XNOR` gates is `UNSAT` at the optimal size $r^*$ — directly probing `TC0FunnelFloor.lean`'s mandatory `XOR`-recruitment law (`secp256k1_small_b2_must_recruit_xor`) at the exact-optimum boundary.
3. **X-Ray 3 — Exact Depth-2 `TC⁰` Width (`MAJ_s ∘ LTF`, `OR_s ∘ LTF`, `XOR_s ∘ LTF` — Minimal Unsolved Smuggler #2):**
   Using multithreaded `OR-Tools CP-SAT` over integer weights $w_{h,j} \in [-W, W]$ ($W \in \{4, 8, 16, 32, 64\}$), we find the exact minimum hidden width $s$ for single-key `lsb(k)` and `isValidSecpX(x)` across $n = 7..61$, testing:
   - whether every optimal `MAJ_s ∘ LTF` curve circuit obeys `PTFDepth2AndDeg3.lean` / `MAJ3SlabPush.lean`'s sign-opposition and $|w_y| \ge 2$ laws,
   - where the exact **`MAJ_3 → MAJ_5`** phase-transition cliff strikes on curves vs. single-clock `aff_shift` / `aff_full` (`evenResidue` width $O(b)$ from `TC0FunnelFloor.lean`).
4. **X-Ray 4 — The `n = p` Crossover Question (When Does Smart Beat Brute Force in Raw Silicon?):**
   Even with an all-powerful SAT oracle turning on the lights, an optimal silicon circuit on an anomalous curve ($n = p$) only switches from a compressed truth table to **Smart's $p$-adic lifting algorithm** once the bitwidth $b$ exceeds the concrete crossover $b^*$ where Smart's `O(b^3)` (schoolbook) / `O(b^{2.585})` (Karatsuba) gate count falls below Lupanov `B_2` (`~2^{b-1}/(b-1)`) or Nečiporuk `MC` (`~2^{b/2}`). Measuring exact `n = p` vs. `n ≠ p` at $b = 4..6$ *and* computing the exact straight-line silicon gate count of verified Smart lifting pinpoints $b^*_{B_2}$ and $b^*_{MC}$ quantitatively.

---

## 2. Conjectured Laws (Pencil Statements)

Let $E_p : y^2 = x^3 + ax + b \pmod p$ have prime order $n$ with base-field bitwidth $b_x = \lceil \log_2 p \rceil$, compressed input $(x_0, \dots, x_{b_x-1}, y_{\text{sign}}) \in \{0, 1\}^{b_x + 1}$ ($y_{\text{sign}} = y \bmod 2$), and inversion target $f(P) = \text{LSB}(k)$ for $P = k \cdot G$ ($1 \le k \le n - 1$).

- **Conjecture 13A (`y_sign` Linearity Dichotomy & Beyond-Degree `MC` Tightness):**
  1. On **in-curve-only** `lsb(k)` over any odd-prime-order curve, negation symmetry $f(x, y_{\text{sign}}) = g(x) \oplus y_{\text{sign}}$ enforces $\text{MC}(f) = \text{MC}(g)$ with $y_{\text{sign}}$ entering purely linearly (outside every `AND` cone), whereas on **total-Boolean** `lsb(k)` (`0` off-curve) $y_{\text{sign}}$ must enter at least one `AND` gate cone and $\text{MC}$ jumps by $\ge +2$.
  2. Exact SAT synthesis on `isValidSecpX` ($b = 5, 6$) and `lsb(k)` ($n \ge 29$) exhibits concrete `UNSAT` witnesses strictly above the algebraic-degree lower bound $\text{MC}(f) > \deg_{\mathbb{F}_2}(f) - 1$.

- **Conjecture 13B (Exact `B_2` Mandatory `XOR` Recruitment vs. Negation-Symmetry Confounding):**
  1. Minimum-size `B_2` circuits for `isValidSecpX` and `lsb(k)` universally require `XOR`/`XNOR` gates at optimal size $r^*$ (`0` linear gates is `UNSAT`), confirming `TC0FunnelFloor.lean`'s `XOR`-recruitment phenomenon even at $b = 4, 5$.
  2. Any apparent `MC` or `B_2` gap between curves and unconstrained Haar-random permutations `rand_perm` on identical active points must be tested against **negation-symmetric random controls `rand_sym`** ($g_{\text{rand}}(x) \oplus y_{\text{sign}}$); if `secp ≈ anom ≈ rand_sym < rand_perm`, the entire gap is pure negation symmetry, not two-clock structure.

- **Conjecture 13C (Exact Depth-2 `TC⁰` `MAJ_3 → MAJ_5` Cliff & `w_y` Weight Anatomy):**
  1. Every exact `MAJ_s ∘ LTF` circuit computing `lsb(k)` on compressed curve coordinates requires opposing signs on $w_y$ and non-unit $|w_y| \ge 2$.
  2. As active curve size $n - 1$ crosses the 3-hyperplane Cover capacity around $n \approx 61$ ($b = 6$), elliptic curves (`secp`/`anom`) and random controls break out of `MAJ_3 ∘ LTF` (`UNSAT` at $s = 3 \implies \text{MAJ}_5$), whereas single-clock `aff_shift` (`OR_2`, `MAJ_3`) and `aff_full` (`MAJ_3`, `XOR_3` via `evenResidue`) remain flat at width $s \le 3$.

- **Conjecture 13D (The `n = p` Silicon Crossover Law):**
  1. At tiny bitwidths $b \in \{4, 5, 6\}$, exact `MC`, `B_2`, and `MAJ_s ∘ LTF` are **statistically indistinguishable** between `secp` ($n \neq p$) and Anomalous ($n = p$) because Smart's $p$-adic lifting circuit (`~14.0 b` mod-$p^2$ mults) costs $10^4$–$10^5$ gates vs. $< 10$ brute-force truth-table gates.
  2. Computing the exact straight-line Boolean circuit of Smart's verified $p$-adic lift yields two distinct asymptotic silicon crossovers: **`b*_B2 ≈ 29–31` bits** (against Lupanov $2^{b-1}/(b-1)$) and **`b*_MC ≈ 47–51` bits** (against Nečiporuk $2^{b/2}$), while in depth-2 `MAJ_s ∘ LTF` no finite-$b^*$ crossover exists at all.

---

## 3. Compass Test (Anti-Natural-Proofs & Loophole Check)

We pre-register **BOTH** exact Compass/Loophole kill criteria before inspecting the solver output:
- **Paul's `n = p` Loophole Test:** Compare `secp`/`ec` ($n \neq p$) head-to-head against verified anomalous curves ($n = p$) of the **exact same prime order $n$** across $n \in \{7, 11, 13, 19, 23, 29, 31, 43\}$. If exact `MC`, `B_2`, and `MAJ/OR/XOR ∘ LTF` show zero systematic gap at $b = 4..6$, any claim of small-$b$ two-clock separation MUST be marked **`ERASED (fails Loophole Test)`** and explained strictly through the Exp 4 silicon crossover $b^*$.
- **Razborov–Rudich Random-Permutation Compass Test:** Compare curves against **BOTH** unconstrained `rand_perm` (5 seeds, exact same input subset & output Hamming weight) **AND** negation-symmetric `rand_sym` (5 seeds, $g_{\text{rand}}(x) \oplus y_{\text{sign}}$ on the exact same valid $x$-subset). Any metric that fails to separate `secp` from `rand_sym` (or whose gap vs. `rand_perm` vanishes once `rand_sym` is added) MUST be marked **`ERASED (fails Compass Test)`**!
- **Where Sketch 13 Safely Passes:**
  1. Single-clock (`aff_shift`/`aff_full`) vs. Curve separation in **total-Boolean** `MC`/`B_2` and depth-2 **`MAJ_3 → MAJ_5`** (`n = 61`, matching `TC0FunnelFloor.lean`'s unconditional depth-2 separation, which does not hit Razborov–Rudich).
  2. Structural coordinate-anatomy theorems (`y_sign` linearity dichotomy, `w_y` sign-opposition & $|w_y| \ge 2$ necessity, exact `MC > deg - 1` certificates, and exact Smart silicon crossover $b^*$).

---

## 4. Eraser Test Plan (4-Experiment Ephemeral Colab CPU Protocol)

Implemented in [`colab-sat-xray/sat_circuit_xray.py`](colab-sat-xray/sat_circuit_xray.py) using `PySAT` (`CaDiCaL195`, hard OS-enforced `SIGKILL` per-call time-boxing across 6 fork-parallel workers) and `OR-Tools CP-SAT` (8 search workers) across 21 exhaustively verified curves ($b = 4..6$, $n = 7..61$) plus matched `aff_shift`, `aff_full`, `rand_sym`, and `rand_perm` controls:

| Experiment | Exact Synthesis Target & Encoding | Pre-Registered Survival Condition | Explicit Eraser Kill Condition |
|---|---|---|---|
| **Exp 1 — Exact `MC`** | Stoffelen / Boyar–Peralta SAT (`CaDiCaL195`) on `isValidSecpX` ($b = 4..6$, in-field & total) and `lsb(k)` ($n = 7..61$ in-curve; $b = 4, 5$ total). Extract `AND`-depth, `XOR` fan-in, `y_sign` cone. | Exact `UNSAT` at $m - 1$ + verified `SAT` blueprint at $m$; crisp `y_sign` linear (in-curve) vs. nonlinear (total) dichotomy; concrete `MC > deg - 1` witnesses; total-Boolean curve > single-clock gap. | If `secp` (`n ≠ p`) matches `anom` (`n = p`) and `rand_sym` across $n = 7..61$, **ERASE** small-$b$ `MC` as a two-clock / non-natural separator! If in-curve `secp < aff`, expose don't-care sparsity! |
| **Exp 2 — Exact `B_2` & `XOR` Share** | Knuth / KKY `B_2` DAG SAT (`CaDiCaL195`, co-lex symmetry breaking) on `isValidSecpX` ($b = 4, 5$) and `lsb(k)` ($n = 7..19$ in-curve; $b = 4$ total) + `forbid_xor` mandatory-`XOR` proof at $r^*$. | Exact `UNSAT` at $r^* - 1$, verified `B_2` DAG at $r^*$, and `UNSAT` at `(r*, 0 XOR)` proving mandatory `XOR` recruitment; total-Boolean curves > single-clock. | If `secp`, `anom`, and `rand_sym` have indistinguishable `B_2` size and mandatory `XOR` rates, **ERASE** small-$b$ `B_2`/`XOR`-fraction as a curve-vs-random or two-clock separator! |
| **Exp 3 — Exact Depth-2 `TC⁰` (`CP-SAT`)** | `OR-Tools CP-SAT` exact minimum width for `MAJ_s ∘ LTF`, `OR_s ∘ LTF`, `XOR_s ∘ LTF` ($W \in \{4, 8, 16, 32, 64\}$) on `isValidSecpX` ($b = 4..6$) and `lsb(k)` ($n = 7..61$). Inspect `w_y` signs & magnitudes. | `100%` opposing `w_y` signs and non-unit `|w_y| ≥ 2` on curves; sharp `MAJ_3 → MAJ_5` breakout on curves by $n = 61$ while `aff_shift`/`aff_full` stay at `MAJ_3`. | If `secp`, `anom`, and `rand_sym` share identical depth-2 scaling (including `anom6_p61` breaking `MAJ_3` too!), record honestly that depth-2 `TC⁰` does **not** separate $n \neq p$ from $n = p$ or random! |
| **Exp 4 — Smart `n = p` Verification & Crossover** | Live 100% verification of Smart's (1999) $p$-adic lift on all 10 anomalous curves ($p = 7..61$) + concrete straight-line `MC`/`B_2` silicon gate compiler (schoolbook & Karatsuba, compressed & uncompressed) vs. Lupanov & Nečiporuk bounds. | Exact verified recovery on 10/10 anomalous curves + exact quantitative crossover bitwidths $b^*_{B_2}$ and $b^*_{MC}$ explaining Exp 1–3's null $n = p$ gap at $b = 4..6$. | Any hand-waving or conflation of $2^b/b$ (`B_2`) with $2^{b/2}$ (`MC`) is forbidden; report both exact crossovers and honest `SURVIVED`/`ERASED` scorecard. |

---

## 5. Post-Experiment Verdict Summary (See [`sat-xray-results.md`](sat-xray-results.md))

- **`SURVIVED`:**
  1. **Exact `y_sign` Linearity Dichotomy (`Exp 1B` vs. `Exp 1C`):** On **`21 / 21`** in-curve elliptic curves ($n = 7..61$), `CaDiCaL195` achieves `MC(x, y_sign) = MC(g(x))` with `y_sign` **100% outside every `AND` cone** (`21/21` linear in output `XOR`); on **`8 / 8`** total-Boolean curves (`0` off-curve), `y_sign` enters an `AND` cone **100% of the time** and `MC` jumps by **`+2` to `+4` `AND` gates**!
  2. **Exact Beyond-Degree `MC` & Worst-Case `isValidSecpX` Saturation (`Exp 1A`):** Total `isValidSecpX` hits the universal maximum `MC = 3` ($b = 4$), `MC = 4` ($b = 5$), and **`EXACT MC = 5` on 6-bit `secp6k1` ($p = 43, N = 64$)**; in-field `b = 5, 6` curves yield strict `UNSAT` witnesses **`EXACT MC = 4 > deg - 1 = 3`**!
  3. **100% Universal Mandatory `XOR` Recruitment in Optimal `B_2` (`Exp 2A–2C`):** **`10 / 10`** solved `isValidSecpX` curve instances and **`100%`** of `r* ≥ 2` `lsb(k)` curve instances prove `UNSAT` with `0` `XOR`/`XNOR` gates at optimal `B_2` size $r^*$ — AND total-Boolean `B_2` cleanly separates single-clock `aff` (`B_2 = 5`) from curves (`B_2 = 6..7+`) at $b = 4$!
  4. **Exact `MAJ_s ∘ LTF` `w_y` Anatomy Law & `n = 61` `MAJ_3 → MAJ_5` Cliff (`Exp 3`):** **`21 / 21` (`100%`)** of exact `MAJ_s ∘ LTF` curve blueprints use **opposing `w_y` signs** and **`0 / 21` (`0%`)** fit inside unit $|w_y| \le 1$ (confirming `MAJ3SlabPush.lean`!). At $n = 61$, `anom6_p61` breaks `MAJ_3` (`UNSAT` proved at $s = 3$ for $W = 8, 16 \implies$ **`EXACT MAJ_5`, `OR_7`**), while `aff_shift` stays locked at **`MAJ_3`, `OR_2`, `XOR_2`** across *every* $n = 7..61$ and `aff_full` stays at **`MAJ_3`, `XOR_3`** (even as its monotone `OR` width explodes to $\ge 8$)!
  5. **Verified Smart `p`-adic Lift (`10/10` Curves) & Dual Silicon Crossovers (`Exp 4`):** Smart's lift recovers `100%` of discrete logs on all 10 anomalous curves ($p = 7..61$, exposing that all four $a = 0$ curves require $a_{\text{lift}} = p$ to dodge the canonical $j = 0$ lift!), and exact silicon compilation pinpoints **`b*_B2 = 29–31` bits** (Lupanov) and **`b*_MC = 47–51` bits** (Nečiporuk), proving quantitatively why $b = 4..6$ dark rooms sit `~10,000×` below the $n = p$ breakaway!
- **`ERASED (fails Loophole Test & Compass Test)`:**
  1. **Small-$b$ (`b = 4..6`) `secp` ($n \neq p$) vs. Anomalous ($n = p$) Separation:** **ERASED!** Head-to-head across **8/8** matched-order rungs ($n = 7..43$) in-curve and **3/3** total-Boolean rungs, `ec_prime`/`secp` and `anom` have **0.00 mean `MC` difference**, indistinguishable `B_2` sizes (`±1` gate noise), and identical `MAJ_3` thresholds!
  2. **Small-$b$ (`b = 4..6`) `secp` vs. Negation-Symmetric Random `rand_sym` Separation:** **ERASED (fails Compass Test)!** Every `MC`, `B_2`, mandatory-`XOR`, and `MAJ/OR/XOR` metric on `secp` and `anom` falls squarely inside the `rand_sym` distribution; the entire apparent gap against unconstrained `rand_perm` (`-1.0` to `-1.4` `MC`, `-2` to `-3` `B_2`) is **100% explained by trivial negation symmetry $f(-P) = 1 \oplus f(P)$**!
  3. **In-Curve-Only Curve vs. Single-Clock `MC` Ordering (`n = 7..43`):** **ERASED (Don't-Care Sparsity Trap)!** On in-curve truth tables, curves show *lower* `MC` than `aff_shift`/`aff_full` purely because `(n - 1)/2` valid $x$-coordinates carry `2×` fewer active points and up to `76.6%` don't-cares (`secp6k1` `15/64`), reversing immediately once total Boolean (`0` off-curve) removes don't-cares!
