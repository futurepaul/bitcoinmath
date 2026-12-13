# Track 2 Phase 2 — Coupled Group Operations, Curve-Only Walls, & the Elliptic Sum-Product Gap

*Companion code (pure Python 3.9+ stdlib, exact $\mathbb{F}_p$ arithmetic, `0.12s`): [phase2_eraser_tests.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track2_hybrid_plucker/phase2_coupled_orbits_and_k37/phase2_eraser_tests.py). None of the Sign-Off #3 files (`PROOF_DRAFT.md`, `MORNING_BRIEF.md`, `eraser4_overnight_audit.py`) were touched.*

---

## Executive Summary (Coffee Version, Zero Hype)

We attacked the single sharpest remaining obstacle for **completely unrestricted bit-routers** (not just $x$-only routers) past the $B = \Theta(\sqrt{n})$ birthday barrier. The experiments uncovered **two clean new algebraic lemmas** — and **exposed three sharp Walls** that tell us *exactly* what will NOT beat $\sqrt{n}$ and where the real frontier lies:

1. **Two New Positive Lemmas (Clean & Elementary):**
   - **Abel–Jacobi Shift Lemma (`P ↦ P + sG` beats `P ↦ 2P`):** For any polynomial wire $w \in \mathbb{F}_p[E]$ of pole degree $2 \le d < n$ ($n$ prime) and any shift $s \not\equiv 0 \pmod n$, **both** affine and Möbius transition equations $M_b(w(P + sG)) = M_a(w(P)) + s$ are non-identical (by Abel's theorem, since $d(-sG) \neq O$) and have **at most $2d$ solutions** across the **entire curve** $n - 1 - s$ (for $w = x$: cap **$\mu = 4$** for *both* affine and Möbius, beating doubling's $5$ and $10$ and doubling the point count from $n/2$ to $n - 2$!). On `secp256k1`, this lifts KST pattern-forcing cutoffs from `151.28` $\to$ **`151.88`** (affine $K_{3,7}$) and `143.88` $\to$ **`144.63`** (Möbius $K_{4,13}$).
   - **6-Line Elliptic Almost-Sidon Lemma:** Any set $S \subset [1, (n - 1)/2]$ on a single line $x(kG) = c k + d$ ($c \neq 0$) satisfies **$r_{S + S}(s) \le 2$ unordered pairs** for every sum $s$ (because $x_1 + x_2 = c s + 2d$ fixes $\lambda^2 = x(sG) + c s + 2d$ up to $\pm \lambda_0$, hence at most two secant lines through $-sG$!). This immediately gives $|S| \le 2\sqrt{n} + 1$ in 6 elementary lines (zero division polynomials!) and $r_{S - S}(s) \le 4$ for every shift $s \neq 0$.

2. **Experiment A Verdict (Coupling `P ↦ 2P` + `P ↦ P + G` / `3P` / GLV `λP`) — THREE WALLS EXPOSED:**
   - **Wall A1 (3-Uniform Hypergraph Exponent Drop):** Tracking triples $(b(P), b(2P), b(P + G)) \in [B]^3$ puts $n$ points into $B^3$ cells. By Erdős's hypergraph KST, forcing even $K_{2, 2, 2}$ requires $B \ll n^{4/11} \approx n^{0.364} < n^{1/2}$, and forcing even *one* repeated pair $(b(P), b(2P))$ requires $B < n^{1/2}$!
   - **Wall A2 (Full-Rank `20 / 20` Curve-Only Counterexample):** Superimposing red (`2P`) and blue (`P + G`) 2-graphs on the **same** $B$ buckets DOES kill every symmetry — adding just **1 forward blue edge ($L \to R$) + 1 reverse blue edge ($R \to L$)** to Proposition 1C's 21 red equations raises rank from `18/20` to **FULL RANK `20/20`** (`rank(A) = rank([A|rhs]) = 20`, unique solution!). **YET** on the **exact same 10 fake lines** over $\mathbb{F}_{211}$, **14/21** pairs already have a blue $L \to R$ curve point (`11/21` completely disjoint from all 42 red endpoints) and **7/21** have a disjoint reverse $R \to L$ point! So even a **full-rank `20/20` coupled red+blue system** still certifies **10 fake (non-ECDLP) lines** uniquely!
   - **Wall A3 (GLV Collapse on `j = 0` Curves):** On $y^2 = x^3 + 7$ ($p \equiv 1 \pmod 3$, including `secp256k1`), $x(\lambda P) = \beta x(P)$ holds identically on **all** $n - 1$ points (verified `30/30` at $p = 43$, `66/66` at $p = 79$) and $\lambda k \bmod n$ splits into $\sim \sqrt{n}$ wrap classes (`25` at $p = 43$, `37` at $p = 79$), killing GLV as a coordinate-wire transition constraint.

3. **Experiment B Verdict (Porting Kopparty–Kothary–Shankar Oct 2026 `$O(p^{2/5})$` to $E(\mathbb{F}_p)$) — EXACT LINEARIZATION WALL (`d_lin = 3` vs. `7` vs. `9`), PLUS ONE REAL FENCE:**
   - **The Exact Algebraic Wall (`d_lin` jump):** Pushing past $\sqrt{n}$ via 3-term additive energy $E_3(S) \ge |S|^6 / (3n)$ (where $k_1 + k_2 + k_3 = k_4 + k_5 + k_6$) turns into a 2D incidence problem with $|\mathcal{P}| \asymp M^2$ points and $|\mathcal{C}| \asymp M^2$ curves:
     - In **$\mathbb{F}_p^\times$** ($g^k = \alpha k + \beta$), fixing $b_1$ gives **straight lines** $v = (b_4 b_5) u - b_4 b_5(b_4 + b_5 - b_1)$ with exact bilinear linearization dimension **`d_lin = 3`** ($\mathbb{P}^2$ point-line incidences — Stevens–de Zeeuw / Rudnev $\mathbb{P}^3$ fires directly!).
     - In **$E(\mathbb{F}_p)$** ($x(kG) = c k + d$), fixing $P_1$ gives **Semaev bi-degree $(2, 2)$ curves** $f_3(u - \gamma, x_R, v) = 0$ with exact bilinear linearization dimension **`d_lin = 9`** ($\mathbb{P}^8$!), and even retaining full $(x, y)$ coordinates via the chord equation $((u + x_Q) - (\gamma + x_R))(x_Q - x_R)^2 - (y_Q + y_R)^2 = 0$ only lowers it to **`d_lin = 7`** ($\mathbb{P}^6$!) — strictly above Rudnev's point-plane ceiling **`d_lin <= 4`** ($\mathbb{P}^3$)!
   - **The Real Fence (Where the Genuine Breakthrough Lives):** Over $\mathbb{R}/\mathbb{C}$, Pach–Sharir gives $O(N^{4/3})$ for *any* 2-parameter bounded-intersection curve family (distinct Semaev curves over $\mathbb{F}_{43}$ intersect in $\le 7$ points, Bézout $\le 16$), which would immediately yield $|S| = O(n^{3/7})$ and an **unconditional** unrestricted-router bound **$B = \Omega(n^{4/7})$**! Over $\mathbb{F}_p$, KST ($K_{2, 17}$-free) only gives $O(N^{3/2})$ (returning $|S| = O(\sqrt{n})$). Beating $O(N^{3/2})$ to $O(N^{3/2 - \varepsilon})$ over $\mathbb{F}_p$ for the Semaev 2-parameter curve family $f_3(u - \gamma, x_R, v) = 0$ (near $N \approx p^{1 - \delta}$) is a clean, self-contained **finite-field incidence geometry Fence** — and solving it would bypass KST and $K_{3,7}$ completely!

---

## Physical Analogy: "The Two-Color Rubber-Band Trap vs. Straight Wires in Glass"

- **Experiment A (Why local equations can't stop fake sculptures):** Imagine trying to prove a wire sculpture can't be secretly bent from 10 straight rods by checking two rules: "red rubber bands link `P` to `2P`" and "blue rubber bands link `P` to `P + G`." If you require the *same* bead `P` to wear both bands at once, the 3D grid of bucket triples ($B^3$) is way too sparse to force collisions past $B = \sqrt{n}$. If you let red and blue bands use *different* beads, any 10 fake rods you pick first already accidentally snag red AND blue curve beads (`24.5%` hit rate per pair on $\mathbb{F}_{211}$!), locking your equations to full rank `20/20` around the **fake** rods!
- **Experiment B (Why $\mathbb{F}_p^\times$ is flat glass while $E(\mathbb{F}_p)$ is curved lenses):** In $\mathbb{F}_p^\times$, adding exponents multiplies field elements ($g^{a+b} = g^a \cdot g^b$), which is flat bilinear algebra: 3-term collisions cast **straight laser lines** (`d_lin = 3`), where modern finite-field point-plane geometry (`d_lin <= 4`) slices straight through $\sqrt{p}$. On an elliptic curve, adding points runs through the curved chord-and-tangent lens: 3-term collisions cast **degree-4 Semaev crescents** (`d_lin = 9`, or `7` with $y$), bending right out of Rudnev's flat 3D room!

---

## Exact Eraser Test Results (`phase2_eraser_tests.py`, `0.12s`)

### 1. Group-Operation Pair Caps & `secp256k1` KST Cutoffs
- **Abel–Jacobi shift cap (`P ↦ P + G`) on $y^2 = x^3 + 7$:**
  - $p = 43$ ($n = 31$): exact max affine $x$-cap = `4` ($\le 4$), exact exhaustive Möbius $x$-cap = `4` ($\le 4$), affine $y$-cap = `4` ($\le 6$).
  - $p = 79$ ($n = 67$): exact max affine $x$-cap = `4` ($\le 4$), affine $y$-cap = `5` ($\le 6$).
- **GLV collapse (`P ↦ λP`) on $y^2 = x^3 + 7$:**
  - $p = 43$ ($\beta = 36, \lambda = 25$): $x(\lambda P) = \beta x(P)$ on `30 / 30` points, `25` wrap classes.
  - $p = 79$ ($\beta = 55, \lambda = 37$): $x(\lambda P) = \beta x(P)$ on `66 / 66` points, `37` wrap classes.
- **Exact `secp256k1` sufficient-inequality KST cutoffs ($\log_2 B_{\max}$, conditional pattern forcing only):**

| Operation & Model | Grid | Points $N$ | Cap $\mu$ | $\log_2 B_{\max}$ |
|---|---|---:|---:|---:|
| `P ↦ 2P`, affine $w = x$ | $K_{3, 7}$ | $(n - 1)/2$ | `4` | `151.2830` |
| **`P ↦ P + G`, affine $w = x$** | $K_{3, 7}$ | $n - 2$ | `4` | **`151.8830`** |
| `P ↦ 2P`, Möbius $w = x$ | $K_{4, 13}$ | $(n - 1)/2$ | `5` | `143.8753` |
| **`P ↦ P + G`, Möbius $w = x$** | $K_{4, 13}$ | $n - 2$ | `4` | **`144.6307`** |
| `P ↦ 3P`, affine $w = x$ | $K_{3, 7}$ | $(n - 1)/3$ | `9` | `150.2301` |
| `P ↦ P + G`, affine $w = y$ | $K_{3, 7}$ | $n - 2$ | `6` | `151.5320` |
| `P ↦ P + G`, Möbius $w = y$ | $K_{4, 13}$ | $n - 2$ | `6` | `144.2965` |

### 2. Experiment A — Coupled Red (`2P`) + Blue (`P + G`) Audit on Proposition 1C (`p = 211, n = 199`)
- **21 red `2P` equations alone:** `rank(A) = 18 / 20` (2 symmetries: global scaling + constant shift $(L + \delta, R + 2\delta)$).
- **Same 10 fake lines scanned for blue `P ↦ P + G` hits ($R_j(x(Q + G)) = L_i(x(Q)) + 1$):**
  - Forward $L \to R$ blue hits: **`14 / 21`** pairs (`11 / 21` completely disjoint from all 42 red endpoints!).
  - Reverse $R \to L$ disjoint blue hits: **`7 / 21`** pairs!
- **Rank progression on the SAME 10 fake lines:**
  - `21 red + 1..11 forward blue (L → R)`: `rank(A) = rank([A|rhs]) = 19 / 20` — **subtle symmetry caught by the eraser test:** bipartite scaling+shift $L'_i = \lambda L_i + (1 - \lambda)$, $R'_j = \lambda R_j + 2(1 - \lambda)$ preserves *both* red and forward blue equations simultaneously!
  - `21 red + 1 forward blue + 1 reverse blue`: **`rank(A) = rank([A|rhs]) = 20 / 20`** — **zero symmetries left, UNIQUE consistent solution, and it is STILL the 10 FAKE non-ECDLP lines!**
- **Random fake line pairs over $\mathbb{F}_{211}$:** `98 / 400` (**`24.50%`**) admit *both* a red `2P` curve point and a blue `P + G` curve point simultaneously!
- **Concrete routers on `p = 211` ($n = 199$) at $B = 19 \approx n^{0.556}$ ($B^2 = 361, B^3 = 6859$):**
  - `x mod 19`: `|E_2| = 85`, `|E_+1| = 146`, `|E_2 ∩ E_+1| = 39`, `max 3-triple = 1`, `max_s r_{A_b - A_a}(s) = 5`.
  - `random`: `|E_2| = 87`, `|E_+1| = 150`, `|E_2 ∩ E_+1| = 45`, `max 3-triple = 2`, `max_s r_{A_b - A_a}(s) = 6`.
  - Combinatorial Wall check: pure difference bounds $r_{A_b - A_a}(s) \le 4$ alone cannot beat $B = \sqrt{n}$ (random partitions at $B = n^{0.55}$ already have $O(1)$ max difference multiplicity!).

### 3. Experiment B — Elliptic Almost-Sidon Lemma & Exact Linearization Dimension `d_lin`
- **Single-line audit on $y^2 = x^3 + 7$ (all 6 prime-order curves $n < p \le 433$):**
  - `p = 43, 79, 97, 211, 349, 433` ($n = 31, 67, 79, 199, 313, 397$): max full-curve line sizes `4, 6, 5, 7, 8, 7` (all far below both $\sqrt{n}$ and $n^{0.4}$); every line satisfied `max r_{S+S} <= 1` (proved bound `<= 2`), `max r_{S-S} <= 2` (proved bound `<= 4`), and every non-trivial 6-tuple (`28, 2, 16, 6, 4` across the 5 larger curves) satisfied $f_3(x_2 + x_3 - \gamma, x(P_4 + P_5), x(P_1 + P_2 + P_3)) = 0$ identically!
- **Exact bilinear linearization dimension `d_lin` over $\mathbb{F}_{43}$:**
  - $\mathbb{F}_p^\times$ 3-term line $v - (b_4 b_5) u + b_4 b_5(b_4 + b_5 - b_1) = 0$: **`d_lin = 3`** ($\mathbb{P}^2$ point-line — Stevens–de Zeeuw / Rudnev $\mathbb{P}^3$ fires!).
  - Elliptic Semaev $f_3(u - \gamma, x_R, v) = 0$ ($j = 0$ and generic $a = 1$): **`d_lin = 9`** ($\mathbb{P}^8$ — blocked from Rudnev $\mathbb{P}^3$!).
  - Elliptic $(x, y)$ chord $((u + x_Q) - (\gamma + x_R))(x_Q - x_R)^2 - (y_Q + y_R)^2 = 0$: **`d_lin = 7`** ($\mathbb{P}^6$ — still $> 4$, blocked from Rudnev $\mathbb{P}^3$!).
- **Pairwise intersection of distinct Semaev curves $C_{\gamma, x_R}$ over $\mathbb{F}_{43}$ (`435` pairs):** `min = 0`, `avg = 1.02`, **`max = 7`** (Bézout $\le 16$, $K_{2, 17}$-free).
- **Honest Literature Note on Kopparty–Kothary–Shankar (Oct 2026, `arXiv:2610.33452`):** Public summaries report KKS achieves $(1 + o(1))\sqrt{Dp}$ via the Johnson bound and $O(p^{2/5})$ for $D = 1$ via finite-field sum-product phenomena (we did not inspect the full PDF text, so the `d_lin = 3` vs. `7` / `9` comparison above is our own structural diagnostic; also note classical Weil/Ahmadi–Shparlinski character sums hit the same $\sqrt{p}$ wall on a single line!).

---

## Walls vs. Fences Summary Table

| Target Idea | Verdict | Exact Reason |
|---|---|---|
| `P ↦ P + G` shift cap for $S = 1$ polynomial wires | **PROVED LEMMA** | Abel's theorem gives $\mu \le 2d$ (`4` for $x$, affine & Möbius!) on $n - 2$ points $\implies$ `secp256k1` cutoffs `151.88` / `144.63`. |
| Single-line $x(kG) = c k + d$ bound $|S| \le 2\sqrt{n}$ | **PROVED LEMMA** | 6-line Elliptic Almost-Sidon proof: $r_{S+S}(s) \le 2$ unordered pairs via secant slope $\lambda^2 = x(sG) + cs + 2d$. |
| 3-uniform coupled hypergraph $(b(P), b(2P), b(P+G))$ | **WALL** | $n$ points in $B^3$ drops forcing threshold to $B \ll n^{4/11} < n^{1/2}$. |
| Coupled red (`2P`) + blue (`P+G`) local subgraph equations | **WALL** | Even at **full rank `20/20`**, fake lines admit abundant disjoint red+blue curve witnesses (`24.5%` per random pair!). |
| GLV `P ↦ λP` transition bound on `secp256k1` (`j = 0`) | **WALL** | $x(\lambda P) = \beta x(P)$ collapses identically on all $n - 1$ points with $\sim \sqrt{n}$ wrap classes. |
| Naive Rudnev $\mathbb{P}^3$ port of 3-term incidences to $E(\mathbb{F}_p)$ | **WALL** | Linearization dimension jumps from `d_lin = 3` ($\mathbb{F}_p^\times$) to **`7`** (chord) / **`9`** (Semaev) $> 4$. |
| Sub-$\sqrt{n}$ single-line bound $|S| = O(n^{1/2 - \varepsilon})$ on $E(\mathbb{F}_p)$ | **REAL FENCE** | Reduces cleanly to beating $O(N^{3/2})$ for the 2-parameter Semaev curve family $f_3(u - \gamma, x_R, v) = 0$ over $\mathbb{F}_p$ (or an intrinsic elliptic sum-product / polynomial-method bound!). |

---

## Two Fresh Intuition Questions for Paul Over Morning Coffee

1. **Question 1 (Breaking `d_lin = 7` via *Quadratic* vs. *Linear* Lenses):**
   In $\mathbb{F}_p^\times$, a 3-term match $(k_1 + k_2 + k_3 = k_4 + k_5 + k_6)$ turns into **straight lines** (`d_lin = 3`), whereas on an elliptic curve it turns into **Semaev crescents** (`d_lin = 7` or `9`) because elliptic addition squares the chord slope ($\lambda^2 = x_1 + x_2 + x_3$). Instead of forcing the curve into a flat 3D room, what if we change the **wire itself** (or parameterize *pairs* of points on $E$ by their **chord line** $y = \lambda x + \nu$, which lives naturally in the *dual projective plane* $\mathbb{P}^{2*}$ where $P + Q + R = O$ IS a straight line!)? Could tracking the **chord slopes $\lambda$** instead of the $x$-coordinates fold a 3-term or 4-term elliptic collision back down into `d_lin <= 4`?

2. **Question 2 (Global Orbit Coupling Without $B^3$):**
   Experiment A showed that *local* red (`2P`) + blue (`P + G`) equations on 10 fake lines still have full-rank `20/20` fake curve witnesses, because the red beads and blue beads don't have to be the *same* points — while forcing one bead to hit 3 buckets drops us into $B^3$ ($B < n^{4/11}$). Is there a **global** property of the true discrete log — like **monotonicity / small wraparound of $k \in [1, n - 1]$**, or **spectral expansion / mixing of the Schreier graph** $(k \mapsto 2k, k \mapsto k + 1)$ across the $B$ buckets — that separates true ECDLP from fake curve-only solutions *without* ever needing a 3-uniform hypergraph?
