# Sketch 09 — Goldreich-4 `N = m + 1` Frontier Hunt: Dynamic `2XOR-Collapse`, Pure-Quadratic `Cycle-Beam`, Polynomial-Bending `#SAT` Proxies & Time-Boxed `Bounded-CDCL-Avoid`

- **Status:** `TESTED` (Eraser Test #7 implemented in [`tools/rhofloor-miner/src/g4_eraser.rs`](../tools/rhofloor-miner/src/g4_eraser.rs); empirical log in [`g4-eraser-results.md`](g4-eraser-results.md))
- **Target Frontier Cliff:** The exact **1-resilient `Goldreich4_Unif` ($y_i = x_a \oplus x_b \oplus x_c x_d \oplus c_i$) brick wall at minimal stretch $N = m + 1$** exposed by Wave 18's [`beam-eraser`](beam-eraser-results.md):
  - While `Goldreich3_Unif` ($x_a \oplus x_b x_c$) collapsed 100% all the way to $N = m + 1 = 65$ at $m = 64$ in `0.08 ms` (constant depth `2.4`),
  - `Goldreich4_Unif` fell $21\times$ below linearization (`100%` at $N = 2m = 128$, `N_100 = 116`) **yet hit a hard `0%` brick wall at $N = m + 1$ (`m = 64`, `12%` at `m = 48`)**, because:
    1. Every output carries **two** linear variables ($x_a \oplus x_b$), blocking single-variable zero-percolation when one quadratic dial is pinned to `0`;
    2. **1-resilience** ($\hat{f}(\{v\}) = 0$ for every single dial $v$) locks raw Sum-Product BP (`BPSteer`) at a **`100.0%` paramagnetic 50/50 fixed point**;
    3. Plain `SplitBranch_Adaptive` never substituted derived pure 2-XOR equations $x_a = x_b \oplus b$ back into the quadratic `AND` terms of other gates, causing tree depth to climb linearly (`2.8 → 7.8` across $m = 10..64$, overflowing $s_{\max} = 8$).
- **Paul's Debugging Principle:** *"Hold as many variables fixed as you can, fiddle one dial at a time in a way that collapses the search space as you go — as long as we time budget it so it doesn't spin forever."*
- **Three Target Printer Families (Across $m \in \{12, 16, 20, 24, 32, 48, 64\}$ & Tight Stretches $N \in \{m+1, 1.1m, 1.25m, 1.5m, 2m\}$):**
  1. **`Goldreich4_Unif`:** Balanced 1-resilient $y_i = x_a \oplus x_b \oplus x_c x_d \oplus c_i$ on 4 distinct uniform dials.
  2. **`Goldreich4_Hub`:** Hub-heavy 4-probe Cell-Probe cheat-sheet model — 20% of dials (secretly permuted so solvers must discover hubs) host 70% of all `AND` incidences!
  3. **`Goldreich4_DenseLin` (`Goldreich5`):** 2-resilient stress test $y_i = x_a \oplus x_b \oplus x_c \oplus x_d x_e \oplus c_i$ on 5 distinct uniform dials.

---

## 1. Exact Algebraic Mechanisms Behind the 4 New Strategies

### Unified Soundness Engine (`WeightedDsu` + `FactorForce` + Self-Verifying `G4RefutationTree`)

Every certified solver (`2XOR-Collapse`, `Cycle-Beam`, `Bounded-CDCL-Avoid`) outputs a single global target vector $y^* \in \{0, 1, \bot\}^N$ and a complete binary decision tree `G4RefutationTree` checked by a **100% independent zero-enumeration verifier** (`verify_g4_tree`, plus exhaustive $2^m$ checks for all $m \le 16$).

Each leaf maintains a sound **affine substitution map** $\sigma$ (represented by a parity-weighted disjoint-set union `WeightedDsu` tracking proven units $x_v = b$ and 2-XOR contractions $x_u = x_v \oplus b$) plus a bank of proven linear equations `lin_bank`, advancing via two elementary, 100%-verifiable rules over $\mathbb{F}_2[x_0, \dots, x_{m-1}]/(x_v^2 - x_v)$:
1. **`LinearDerive { pins, lin_refs }`:** XOR the $\sigma$-reduced ANFs of committed gates $g_p(x) \oplus y^*_p$ (`p ∈ pins`) and previously proven linear equations (`k ∈ lin_refs`). Verify that **all quadratic monomials cancel to `0`**. The surviving linear equation $\langle \ell, x \rangle = c$ is 100% sound:
   - $\ell = 0, c = 1 \implies$ **`0 = 1` contradiction (leaf refuted!)**;
   - $|\ell| = 1 \implies$ proven unit $x_v = c$ (contracts `dsu`);
   - $|\ell| = 2 \implies$ proven 2-XOR $x_u = x_v \oplus c$ (contracts `dsu`!);
   - $|\ell| \ge 3 \implies$ stored in `lin_bank` (for incremental RREF elimination).
2. **`FactorForce { pins, lin_refs, l1, c1, l2, c2 }`:** XOR the $\sigma$-reduced ANFs of `pins` and `lin_refs`, and verify the resulting degree-2 polynomial is **identically equal** to
   $$(\langle l_1, x \rangle \oplus c_1) \cdot (\langle l_2, x \rangle \oplus c_2) \oplus 1.$$
   Since $A \cdot B = 1$ over $\mathbb{F}_2 \iff (A = 1 \land B = 1)$, this **unconditionally proves TWO linear equations simultaneously** ($\langle l_1, x \rangle = \neg c_1$ AND $\langle l_2, x \rangle = \neg c_2$) with **zero branching**!

---

### Strategy 1 — `2XOR-Collapse` (Dynamic Linear-Component Contraction + Hub-Dial Pinning)

Look at what happens when a pure 2-XOR equation $x_p = x_q \oplus b$ (created whenever a pinned hub dial $x_h = 0$ kills the `AND` of $x_p \oplus x_q \oplus x_h x_d$) is **dynamically substituted back** into EVERY other quadratic gate $g_j$:
- **Sparsity Preservation:** Substituting $x_p \leftarrow x_q \oplus b$ into $x_p x_w$ ($w \neq q$) yields $x_q x_w \oplus b x_w$ — keeping $|E_j| \le 1$ (zero quadratic blowup!) while shrinking the effective dial count **$m_{\text{eff}} \to m_{\text{eff}} - 1$** and collapsing distinct quadratic bins from $\binom{m}{2}$ to $\binom{m_{\text{eff}}}{2}$!
- **Quadratic Self-Annihilation (`x^2 = x` Collapse):** If another gate $g_j$ has `AND` pair $(p, q)$, then
  $$x_p x_q = (x_q \oplus b) x_q = (1 \oplus b) x_q$$
  **destroys the quadratic term completely!** Better yet, if the 2-XOR pin is uncommitted and we choose $b = 1$, then $x_p x_q \equiv 0$, turning $g_j$ into a **brand-new pure 2-XOR**!
- **Quadratic Cross-Collision (`BeamNull` Emission):** Whenever two gates' contracted `AND` pairs collide onto the same root pair $(r_u, r_v)$, their XOR cancels the quadratic term and emits a pure linear equation!
- **Double-Unit Explosion (`AndForceOne` via Linear Self-Collision):** Whenever ANY still-quadratic gate $g_j = x_a \oplus x_b \oplus x_c x_d \oplus c_j$ has its linear endpoints $a, b$ fall into the **same 2-XOR component** ($x_a \oplus x_b = \delta$), $g_j$ collapses to $x_c x_d = y_j \oplus c_j \oplus \delta$. Setting $y^*_j = 1 \oplus c_j \oplus \delta$ fires `FactorForce` and **forces BOTH $x_c = 1$ AND $x_d = 1$ simultaneously** — which in turn resolves EVERY dial in the 2-XOR components of $c$ and $d$!
- **Component-Root Hub Splitting:** Instead of splitting on an isolated single dial, committing a small spanning tree of uncommitted 2-XORs ($2\text{–}4$ dials with alternating parities) and splitting on ONE root dial $x_r \in \{0, 1\}$ fixes **an entire connected component of dials on BOTH children in a single depth step**!

**Percolation Analysis & Critical Seed Calculation for `Goldreich4_Unif` at $N = m + 1$:**
Suppose $k = k_0 + k_1$ dials are fixed ($k_0$ zeros, $k_1$ ones). Each additional `0`-dial creates new direct 1-variable units from two sources: (i) killing the `AND` of a gate that already has one fixed linear dial ($\approx \frac{2N}{m} \cdot \frac{2k}{m}$), and (ii) hitting a linear dial of an existing pure 2-XOR ($\approx \frac{2}{m} \cdot \frac{2N k_0}{m}$). The unit-cascade branching factor is therefore:
$$\mu_{\text{unit}}(k_0, k) \approx 4 \frac{N}{m} \cdot \frac{k + k_0}{m}.$$
Setting $\mu_{\text{unit}} = 1$ at $N = m + 1$ predicts a critical seed of $k + k_0 \approx m / 4$ (i.e., $k \approx m / 6$ under balanced 50/50 splits: $\approx 5.3$ dials at $m = 32$, $\approx 10.7$ dials at $m = 64$ — explaining Wave 18's exact depth-`8` failure at $m = 64$!). **The central empirical question of Sketch 09 is whether dynamic `2XOR-Collapse` + `AndForceOne` + component-root splitting drops the effective tree size $T(m)$ below `B_nodes = 512` at $m = 48, 64$ ($N = m + 1$), or merely improves the constant $\alpha$ in an asymptotic exponential knee $T(m) \sim 2^{\alpha m}$!**

---

### Strategy 2 — `Cycle-Beam` (Linear-Cycle Pure-Quadratic Cancellation + Degree-2 Subspace Refutation)

In `Goldreich4`, the linear pairs $\{(a_i, b_i)\}_{i=0}^{N-1}$ form an undirected graph $G_{\text{lin}}$ on $m$ vertices with $N$ edges and $c \ge 1$ connected components. Every cycle $C$ in $G_{\text{lin}}$ (more generally, every left-nullspace vector $v \in \ker(L^T)$ on `Goldreich5`) **cancels 100% of all linear variables**:
$$Q_C(x) := \bigoplus_{i \in C} x_{c_i} x_{d_i} = \bigoplus_{i \in C} (y_i \oplus c_i) := Y_C.$$
- **Cycle-Space Dimension:** On `Goldreich4` at $N = m + 1$, $\dim(\ker(L^T)) = N - m + c \ge 2$ (empirically $\approx 0.16 m + 1 \approx 10\text{–}12$ independent pure-quadratic cycles at $m = 64$!).
- **Shortest Cycles & 2-Cycles:** At $N = m + 1$, the expected number of **length-2 linear cycles** (parallel linear edges $\{a_i, b_i\} = \{a_j, b_j\}$) is $\binom{m+1}{2}/\binom{m}{2} = \frac{m+1}{m-1} > 1.0$, giving 2-term pure-quadratic equations $x_{c_1} x_{d_1} \oplus x_{c_2} x_{d_2} = Y_C$!
  - If $\{c_1, d_1\} \cap \{c_2, d_2\} = \{u\}$ (a shared-hub star — frequent in `Goldreich4_Hub`!), $Q_C = x_u (x_{v_1} \oplus x_{v_2}) = 1$ **immediately fires depth-0 `FactorForce`** ($x_u = 1$ AND $x_{v_1} \oplus x_{v_2} = 1$, zero splits!).
  - Even with disjoint pairs, fixing $x_{c_1} = 0$ immediately forces $x_{c_2} = 1, x_{d_2} = 1$ (3 dials fixed in 1 split!), while $x_{c_1} = 1$ breaks 1-resilience ($x_{d_1} \oplus x_{c_2} x_{d_2} = 1$).
- **Dickson Rank-2 Symplectic Factorization:** Any pure-quadratic form $Q(x)$ whose alternating adjacency matrix $A$ over $\mathbb{F}_2$ has $\operatorname{rank}_{\mathbb{F}_2}(A) = 2$ (all nonzero rows lie in $\{r_1, r_2, r_1 \oplus r_2\}$) is checked in $O(m)$ bitwise ops for an exact factorization $(L_1 \oplus c_1)(L_2 \oplus c_2) \oplus c_0$, immediately firing `FactorForce`!
- **`Cycle-Beam` Algorithm:** Extract a shortest-cycle basis of $\ker(L^T)$, test degree-2 subspace nulling (`Cycle-Null`) and Dickson rank-2 `Cycle-Factor` (on single basis cycles and pairwise XORs), and perform shallow cycle-guided hub pinning (depth $\le 4$, node budget $\le 64$) targeting hubs that collapse the shortest surviving cycles to rank $\le 2$ or `0 = 1`.

---

### Strategy 3 — `PolyBend-Proxy` (Smooth Polynomial-Bending Marginal Estimator at $t \in \{0.25, 0.50, 0.75, 1.00\}$ + Symmetry-Breaking BP)

Why did Wave 18's `BPSteer` suffer a `100.0%` paramagnetic tie rate on `Goldreich4`? Because in the $\{-1, +1\}$ Walsh-Fourier basis ($z_v = (-1)^{x_v}$),
$$(-1)^{x_a \oplus x_b \oplus x_c x_d} = \frac{1}{2} z_a z_b + \frac{1}{2} z_a z_b z_c + \frac{1}{2} z_a z_b z_d - \frac{1}{2} z_a z_b z_c z_d$$
has zero degree-1 terms ($\mathbb{E}[z_v] = 0$), **yet carries a strong degree-2 covariance $\mathbb{E}[z_a z_b \mid g = y] = (-1)^{y \oplus c} \cdot \frac{1}{2}$**!

We bend the quadratic perturbation smoothly via $x_c x_d \to t \cdot x_c x_d$ ($t \in \{0.25, 0.50, 0.75, 1.00\}$):
$$w_t(x; y_i) = \begin{cases} \mathbf{1}[x_a \oplus x_b = y_i \oplus c_i] & \text{if } x_c x_d = 0, \\ t \cdot \mathbf{1}[x_a \oplus x_b \neq y_i \oplus c_i] + (1 - t) \cdot \mathbf{1}[x_a \oplus x_b = y_i \oplus c_i] & \text{if } x_c x_d = 1, \end{cases}$$
inducing exact pairwise coupling $J_i(t) = (1 - t/2) (-1)^{y_i \oplus c_i}$ (stronger correlation transmission along long cycles at smaller $t$, exact Boolean Goldreich-4 at $t = 1$!).
To break the $\mathbb{Z}_2$ paramagnetic gauge symmetry when scoring candidate gate $g_k$ (Fluctuation-Dissipation / cavity clamping!), we temporarily clamp one linear dial $x_a \in \{0, 1\}$ (turning incident `Goldreich4` gates into 0-resilient `Goldreich3` gates!), run damped bent-BP on both clamps, and average the conditional marginals $\hat{p}_k = \frac{1}{2}\Pr_t[g_k = 1 \mid x_a = 0] + \frac{1}{2}\Pr_t[g_k = 1 \mid x_a = 1]$ (exact on every 2-cycle: $\hat{p} = 0.375$!). On **2-resilient `Goldreich5`**, 1-dial clamping still leaves 1-resilient `Goldreich4` gates, so we also probe **2-dial clamping** $(x_a, x_b) \in \{0, 1\}^2$ to expose the exact $r$-resilience hierarchy!

---

### Strategy 4 — `Bounded-CDCL-Avoid` (Time-Boxed Algebraic Clause-Learning Branch-and-Collapse)

Combines EVERY certified algebraic weapon under a **strict per-instance node budget $B_{\text{nodes}} \le 512$** (zero runaway spinning!):
1. **Dynamic `2XOR-Collapse`** (`WeightedDsu` substitution + causal proof pruning);
2. **Dynamic RREF Gaussian Substitution:** Incremental 64-bit RREF over all derived 3-XOR / 4-XOR equations in `lin_bank` — continuously mining derived weight-1 units and weight-2 2-XORs (including pairwise RREF-row XORs of weight $\le 2$!) and feeding them straight back into `WeightedDsu`!
3. **`FactorForce` (1-Gate `AndForceOne` + 2-Hop Crosstalk Stars):** Checks both single quadratic gates whose linear part lies in RREF span ($x_c x_d = 1 \implies x_c = x_d = 1$) AND pairs of gates sharing an `AND` dial whose combined linear mask cancels mod RREF ($x_c(x_{d_1} \oplus x_{d_2}) = 1 \implies x_c = 1 \land x_{d_1} \oplus x_{d_2} = 1$)!
4. **`BeamNull` Leaf Refutation** on contracted quadratic pairs;
5. **Algebraic CDCL Search Control:**
   - **1-Step Conflict Lookahead:** Tests top candidate hubs (and 2-XOR components / 2-cycles) — if EITHER child immediately refutes at depth $+1$, commit that split immediately (linear chain instead of binary blowup!);
   - **Hardest-Child-First Ordering:** Refutes the harder branch (`x_v = 1`, which emits 3-XORs) FIRST while uncommitted pins are abundant, leaving the easier `x_v = 0` branch (which floods 2-XORs) second;
   - **VSIDS Conflict-Pin Variable Activity:** Bumps activity of all dials occurring in conflict certificates;
   - **CDCL Non-Chronological Backjumping:** If the first child's causally pruned proof **never references the split variable $x_v$**, immediately return that proof for the parent node — pruning the entire sibling subtree for free!

---

## 2. Compass Test (Anti-Natural-Proofs Check)

- **Strategies 1, 2, 4 (`2XOR-Collapse`, `Cycle-Beam`, `Bounded-CDCL-Avoid`):** **PASS THE COMPASS TEST!** All three are deterministic, zero-enumeration, independently machine-verified Range Avoidance (`Avoid`) algorithms. By Korten's theorem ([`RangeAvoidanceDeepFloor.lean`](../RhoFloor/RangeAvoidanceDeepFloor.lean)), any polynomial-time certified `Avoid` for stretching `NC⁰_4` printers yields explicit non-natural circuit lower bounds; conversely, pinpointing an exact exponential tree-size knee $T(m) \sim 2^{\alpha m}$ at $N = m + 1$ quantifies the exact algebraic barrier protecting Goldreich's PRG conjecture.
- **Strategy 3 (`PolyBend-Proxy`):** Honest heuristic `#SAT` marginal proxy — breaks paramagnetic ties and guides minority steering without $2^m$ enumeration, but produces `0%` standalone refutation certificates without an algebraic verifier.

---

## 3. Pre-Registered Quantitative Predictions & Explicit Eraser Kill Conditions

| Prediction | Sharp Quantitative Claim | Explicit Eraser Kill Condition |
|---|---|---|
| **P9-1 (`2XOR-Collapse` & `Bounded-CDCL` vs. Wave 18 `SB_Adapt` on `Goldreich4_Unif`)** | `Bounded-CDCL` ($B_{\text{nodes}} \le 512$) strictly beats Wave 18's `SB_Adapt` across the tight-stretch frontier: pushes `Goldreich4_Unif` minimum stretch $N^*(64)$ well below Wave 18's `99.2` (`1.55m`), lifts `m = 48, N = m + 1` sharply above Wave 18's `12%`, and shrinks mean tree size $T(m)$ across $N \in \{1.25m, 1.5m, 2m\}$. At $N = m + 1$, we explicitly test whether `m = 64` breaks open ($\ge 50\%$ within $B_{\text{nodes}} = 512$) OR reveals an exact exponential percolation knee $T(m) \sim 2^{\alpha m}$. | If `Bounded-CDCL` fails to strictly beat Wave 18's `SB_Adapt` in `Goldreich4_Unif` minimum stretch $N^*(64)$ or tight-stretch success rate at `m = 48, 64`, **ERASE** dynamic linear-substitution collapse advantage! |
| **P9-2 (`Goldreich4_Hub` Cell-Probe `NC⁰_4` Cheat-Sheet Collapse)** | On `Goldreich4_Hub` (20% hubs hosting 70% of `AND`s), `Bounded-CDCL` and `2XOR-Collapse` demolish the printer all the way down to **$N = m + 1$ at $m = 64$** ($\ge 90\%$ success, mean nodes $\ll 512$) — proving hub-heavy 4-probe Cell-Probe cheat sheets collapse at minimal stretch! | If `Bounded-CDCL` fails to achieve $\ge 75\%$ certified avoidance on `Goldreich4_Hub` at $N = 1.25m, m = 64$, **ERASE** hub-cheat-sheet collapse. |
| **P9-3 (`Cycle-Beam` Short-Cycle Scope & Exact Limitation)** | At $N = m + 1$, `Cycle-Beam` extracts $\sim 0.16m + 1$ pure-quadratic cycles and achieves strong shallow-depth (`<= 4`) refutations on `Goldreich4_Hub` and small $m \le 20$, while stalling (`< 25%`) on `Goldreich4_Unif` at $m = 48, 64, N = m + 1$ because $O(m)$ cycles cannot saturate $\binom{m}{2}$ quadratic monomials in $\le 4$ hub fixes without full 2-XOR contraction. | If `Cycle-Beam` ($d \le 4$) solves $\ge 50\%$ of `Goldreich4_Unif` at $m = 64, N = m + 1$, upgrade `Cycle-Beam` to a major positive breakthrough; if it fails even on `Goldreich4_Hub` at $m \le 24$, **ERASE** `Cycle-Beam`. |
| **P9-4 (`PolyBend-Proxy` Resilience-Hierarchy Separation)** | On 1-resilient `Goldreich4_Unif` & `Goldreich4_Hub` ($m = 12, 16, N = m + 1$), 1-dial cavity-clamped `PolyBend-Proxy` ($t \in \{0.25, 0.50, 0.75, 1.00\}$) smashes Wave 18's `100.0%` paramagnetic tie rate down to **`< 25%`**, achieves **`> 65%` true minority-bit accuracy**, and strictly beats `RandCoin` and `RawBP` in avoidance rate and $k^*_{\text{true}}$. On 2-resilient `Goldreich5` (`Goldreich4_DenseLin`), 1-dial clamping stays stuck near `~100%` ties while 2-dial clamping breaks the tie! | If 1-dial `PolyBend-Proxy` fails to drop `Goldreich4_Unif` tie rate below `50%` or fails to beat `RandCoin` in true minority accuracy by $> 10$ percentage points, **ERASE** `PolyBend-Proxy`. |
| **P9-5 (`Goldreich5` 2-Resilience Cliff)** | On 2-resilient `Goldreich4_DenseLin` (`x_a ⊕ x_b ⊕ x_c ⊕ x_d x_e`), pinning $x_h = 0$ leaves 3-XORs instead of 2-XORs, shutting down direct `WeightedDsu` contraction and pushing $N^*(m)$ sharply higher (and `m = 48, 64, N = m + 1` to `0%`), cleanly separating 1-resilient `NC⁰_4` from 2-resilient `NC⁰_5`! | If `Bounded-CDCL` solves $\ge 50\%$ of `Goldreich5` at $m = 64, N = m + 1$ within $B_{\text{nodes}} = 512$, flag an extraordinary 2-resilient breakthrough! |
