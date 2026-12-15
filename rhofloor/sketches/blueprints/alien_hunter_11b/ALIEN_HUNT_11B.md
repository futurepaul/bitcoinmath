# Alien Hunter #11B — Door 2 Raid: Complete Anatomy of the 29 Surviving `NC⁰_4` Orbits, Pure-$\mathbb{Q}$ Kikuchi `AVOID`, & Exact Demi-Bits Boundary

> **Mandate:** Execute a surgical raid on **Door 2** — the exact `29` surviving `NC⁰_4` NPN orbits (`6,592 / 65,536 = 10.0586%`) left standing outside Track 73's `89.94%` (`193 / 222` orbits, `58,944 / 65,536`) linear-stretch `AVOID` frontier:
> 1. Enumerate and completely dissect ALL `29` orbits (and test EVERY linear-stretch escape — asymmetric `(Q_0, Q_1)`, `AI = 1`, pair-gate annihilators, linear-offset quadratic certificates!);
> 2. Construct an explicit, deterministic, **pure-$\mathbb{Q}$** Kikuchi `AVOID` engine conquering **`100%` of all `65,536` `NC⁰_4` predicates** (zero square roots, zero eigenvalues, zero randomness) and hunt sub-$m^{3/2}$ shortcuts; AND
> 3. Pin down the exact **Siegenthaler / `MST06` / `AL16` / Demi-Bits / $\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{P}/\mathrm{poly}$** cryptographic wall with zero illusions!
>
> **Reproducibility:** Every exact `222`-orbit (`65,536`-predicate) rational Simplex primal/dual certificate, `18`-vs-`11` linear-offset split, live exhaustive `11a`/`11b` run (`0 / 1,024` hits + exact `Q-LDLᵀ`), Lemma 11B-2L stress check (`max LHS/RHS = 0.5117 <= 1.0`), pure-$\mathbb{Q}$ $\Phi_{D, p}$ Kikuchi schedule, ZERO-FLOAT pure-`Fraction` $m = 8$ run, sub-$m^2$ exact `Q-Congruence-Gershgorin` run up to $m = 20$, `0x1ee1`-vs-`0x1be4` 2-cycle bent-quadratic separation, Siegenthaler census, and `432 / 432` exact rational de Casteljau Bernstein positivity proof below is reproduced deterministically with zero external dependencies by [probe_alien11b.py](probe_alien11b.py) pinned to CPU Core 3 (`taskset -c 3 python3 -W error -B probe_alien11b.py`, `12.87s`, exit `0`, zero warnings, `0 / 31` unused top-level `def`s). Complete rigorous proofs are in [DOOR2_PROOFS_11B.md](DOOR2_PROOFS_11B.md). Zero `.lean` files were touched.

---

## Executive Debrief for Paul: Five Genuine New Theorems, One Sharp Correction, & The Exact `0.2197%` Demi-Bit Core

Dissecting the `29` surviving `NC⁰_4` orbits (`6,592` predicates) from first principles yielded **five unconditional new theorems**, caught **one subtle Simplex-vertex artifact in Alien 7A (`Theorem 7A-1D`)**, and collapsed the entire cryptographic demi-bit frontier of `NC⁰_4` down to **EXACTLY `2` NPN orbits (`144 / 65,536 = 0.2197%`)** — while uncovering an unexpected structural split *between* those two final orbits!

### 1. WHAT BROKE THROUGH (Five Unconditional New Theorems!)
1. **The `18`-vs-`11` Linear-Offset Quadratic Dichotomy — Pushing Polarity-Balanced Linear `AVOID` from `89.94%` to `92.24%` / `93.80%` (`Theorem 11B-1B`):**
   * While **all `29` orbits** resist single-gate symmetric/asymmetric quadratic certificates (`Theorem 11B-1A`: exact `2`-wise matching fiber distributions $\nu_0, \nu_1$, exact `AI = 2`, zero `1`-shared-var pair-gate linear annihilators), **ONLY `18 / 29` orbits (`4,064` predicates)** admit a **1-wise uniform** Farkas dual ($\mathbb{E}_{\nu_0}[z_k] = \mathbb{E}_{\nu_1}[z_k] = 0$, triggering our **Markov Tree-Gluing Multi-Gate Degree-2 Barrier** on arbitrary acyclic hypergraphs!).
   * Every single one of the remaining **`11 / 29` orbits (`2,528` predicates = `38.35%` of the entire hard core!)** admits an exact rational **Linear-Offset Quadratic Certificate** $(-1)^{P(x)} Q(z) + L(z) \ge 1$ ($\deg Q \le 2$, purely linear $L(z) = \sum \beta_k z_k$!):
     - **Subfamily 11a (`7` Single-Pin Orbits = `1,504` predicates: `0x0369, 0x0679, 0x06b9, 0x06f9, 0x166b, 0x1689, 0x1796`):** Pairing opposite-polarity gates on the single pin wire cancels $L(z)$ **identically**, feeding directly into Track 73's pure-$\mathbb{Q}$ Gershgorin-BSS at **TRUE LINEAR STRETCH $N = 108 L^2(m+1)$** — lifting polarity-balanced `NC⁰_4` linear `AVOID` from `89.94%` to **`60,448 / 65,536 = 92.24%` (`200 / 222` orbits)**! (Verified live with exact `Q-LDLᵀ` and `0 / 1,024` hits on `0x06f9` at $N = 60$, `0x0369` at $N = 160$, `0x1689` at $N = 360$!) On single-polarity worst-case instances, Gershgorin-BSS forces the pin wire to $0$ on $(1 - \varepsilon/2) N$ gates, reducing worst-case linear `AVOID` cleanly to the **Remote Point Problem (`RPP`)** on $3$-sparse linear codes.
     - **Subfamily 11b (`4` Multi-Pin Orbits = `1,024` predicates: `0x168b` [`7_deg4_bent`, $e_{\mathrm{AL16}} = 3$!], `0x16a9, 0x16ad, 0x16e9`):** Whenever $0 \in \operatorname{conv}(\{\ell_i\})$ with bounded rational LP weights $w_i \ge 0$, global cancellation $\sum w_i L_i(z) \equiv 0$ feeds into our fixed-order pure-$\mathbb{Q}$ $\Phi_{D, p}$ barrier at **NEAR-LINEAR STRETCH $O(m \log m)$** — reaching **`61,472 / 65,536 = 93.80%` (`204 / 222` orbits)**! (Verified live with exact `Q-LDLᵀ` and `0 / 1,024` hits on `0x168b` and `0x16e9`!)
2. **Exact Non-Commutative Power-Barrier $\Phi_{D, p}$ & Universal Pure-$\mathbb{Q}$ Kikuchi `AVOID` for `100%` of `NC⁰_4` (`Lemma 11B-2L` & `Theorems 11B-2A–2B`):**
   * We proved an **8-line Araki–Lieb–Thirring + Schatten–Hölder non-commutative averaging inequality** for the purely rational barrier $\Phi_{D, p}(R) = \operatorname{tr}((D R^{-1})^p) \in \mathbb{Q}$ ($p = O(\log m)$, **zero square roots, zero eigenvalues, zero matrix exponentials!**).
   * Combined with **heavy-pair splitting** ($\tau = O(\log m)$), **degree-weighted Cauchy–Schwarz** ($\gamma_v = k_v$, killing arbitrary worst-case heavy-vertex degrees in one line and yielding a **strictly diagonal, $\sigma$-independent variance majorant** $\Delta_t^2 \preceq V_t$ with $\operatorname{tr}(\sum V_t) \le 24 \tau L_3^4 m$!), and lockstep dual-barrier selection $\Psi_{\mathrm{total}} = \Phi_{D_2, p}/P_2 + \Phi_{D_K, p}/P_K \le 2$, **100% OF ALL `65,536 / 65,536` `NC⁰_4` PREDICATES** (worst-case arbitrary mixed hypergraph, arbitrary repeated wires!) admit deterministic pure-$\mathbb{Q}$ `AVOID` at explicit closed-form stretch **$O(m^{3/2} (\log m)^{3/2})$** (and **$O(m^{3/2} \log m)$** on bounded-co-degree hypergraphs!).
   * Verified **100% ZERO-FLOAT end-to-end pure-`Fraction`** on `0x1be4` at $m = 8, N = 60 < m^2 = 64$ (`EXACT Q-LDLᵀ`, `0 / 256` hits!), plus exact `Q-Congruence-Gershgorin` ($U_q R_q U_q^\top$) strictly below $m^2$ at $m = 12, 16, 20$ (`0x1be4`: `0.684 m^2`, `0.650 m^2`; `0x169a`: `0.977 m^2`)!
3. **Surprise 2-Cycle Bent-Quadratic Separation Between the Two Final Orbits `0x1ee1` and `0x1be4` (`Theorem 11B-2C`):**
   * Classic **Goldreich $P_4$ (`0x1ee1`, size `48`)** collapses on 2-cycles sharing its linear pair $\{x_0, x_1\}$ to the bent quadratic $B_2 = x_2 x_3 \oplus x'_2 x'_3$, which has exact **$\deg_{\pm}(B_2) = 2$** ($L = 7$, explicit formula!) $\implies$ **zero-log-factor $O(m^{3/2})$** deterministic pure-$\mathbb{Q}$ Gershgorin-BSS on $(m+1) \times (m+1)$ matrices (verified live at $m = 10, N = 280$: `126` cycles, `EXACT Q-LDLᵀ`, `0 / 1,024` hits!).
   * **Twisted MUX-XOR (`0x1be4`, size `96`)** STRICTLY RESISTS 2-cycle collapse: its 2-cycle XOR $C_2 = x_0(x_1 \oplus x_2) \oplus y_0(x_1 \oplus y_2)$ has **$\deg_{\pm}(C_2) = 3$**! Yet `0x1be4` has an exact degree-$3$ Fourier identity $(-1)^{0\text{x}1\text{be}4} = \frac{1}{2}(z_1 z_3 + z_2 z_3 + z_0 z_1 z_3 - z_0 z_2 z_3)$ with ZERO degree-$4$ mass ($L = 2, L_3 = 1$), making direct Kikuchi easiest on `0x1be4`!
4. **Sharp Correction to Alien 7A (`Theorem 11B-1C`):**
   * Orbits **`0x1683` (`192`)** and **`0x16ad` (`384`)** (`576` predicates in `4_cub_nondec`) **DO** possess exact $3$-parity $3$-plane Farkas duals (`x_0 ⊕ x_3 = 1` and `x_1 = 0`), correcting Alien 7A's Simplex-vertex artifact (`1,088 -> 512`)! Across $\mathcal{S}_{29}$, **`26 / 29` orbits (`6,080` tables, `92.23%`)** have $3$-parity $3$-planes and $e_{\mathrm{AL16}} = 2$, while **ONLY `3 / 29` orbits (`512` tables: `0x1681, 0x168b, 0x19e1`, ALL `7_deg4_bent` and ALL unbalanced)** have $e_{\mathrm{AL16}} = 3$ and genuinely 4D duals!
5. **Complete Exact-Bernstein Demi-Bit Destruction of `27 / 29` Orbits & Exact `MST06` $L$-Cycle Cancellation (`Theorems 11B-3A–3C`):**
   * **Signed AND Unsigned Goldreich models:** ALL **`27 / 29` non-$1$-resilient surviving orbits (`6,448 / 6,592` predicates = `15` unbalanced [`4,672`] $\cup$ `12` balanced $0$-resilient [`1,776`])** are destroyed as demi-bit generators at **linear stretch $N = O(m)$** by a 5-channel $O(N)$-time 1-sided test — certified across ALL **`432 / 432` input-negation variants** via **exact rational de Casteljau Bernstein subdivision (`<= 7` leaves, zero float!)**!
   * **Exact PRG vs. Demi-Bit Boundary:** By Siegenthaler (`d + t <= 3`), **`NC⁰_4` has ZERO superlinear 2-sided PRGs** (`MST06` $L$-cycles break BOTH `0x1ee1` and `0x1be4` as PRGs at $N = m^{1+\delta}$ with bias $2^{-L} = \Omega(1)$; the PRG wall starts at `NC⁰_5` Goldreich $P_5$!). **YET** for 1-sided demi-bits / `AVOID`, every `MST06` $L$-cycle produces $B_L = \bigoplus_{r=1}^L u_{2r-1} u_{2r}$ of exact $\deg_{\pm}(B_L) = L$, requiring $M = m^{L/2}$ cycles $\iff (N/m)^L \ge m^{L/2} \iff \mathbf{N \ge m^{3/2}}$ for EVERY $L \ge 2$! Thus **`0x1ee1` (`48`) and `0x1be4` (`96`) (`144 / 65,536 = 0.2197%`)** form the exact irreducible `NC⁰_4` demi-bit core in $[O(m), m^{3/2 - \varepsilon}]$!

---

## Probe 1 Master Table — Complete Exact Census of All 29 Surviving `NC⁰_4` Orbits (`6,592` Predicates)

*(Columns: `Sz` = NPN orbit size [sum = `6,592`]; `Wt` = Hamming weight; `Deg` = ANF degree; `Res` = resiliency order [`-1` unbalanced]; `AI` = exact $\mathbb{F}_2$ algebraic immunity [all `2`]; `e_AL` = exact `AL16` rational degree; `3P` = count of $3$-parity affine $3$-planes; `a2` = $\dim I_2(P^{-1}(0)) / \dim I_2(P^{-1}(1))$; `L1` / `L3` = exact optimal PTF-3 total & cubic $\ell_1$-norms; `Split` = `1W` [1-wise-uniform Tree-Gluing barrier] vs. `1P`/`2P`/`3P` [Linear-Offset Quadratic pin count]. All `29` have `LinAnn = NONE`, exact `2`-wise matching $(\nu_0, \nu_1)$, and `PairLinAnn = 0`.)*

| # | Hex | Sz | Wt | Deg | Res | AI | `e_AL` | `3P` | `a2` | `L1` | `L3` | Split | Exact ANF |
| -: | :--- | ---: | -: | -: | -: | -: | -: | -: | :---: | ---: | ---: | :---: | :--- |
| 1 | `0x0369` | 384 | 6 | 3 | `-1` | 2 | 2 | 1 | `1/5` | `5` | `3/2` | **`1P`** | `1 + x0 + x1 + x2 + x0x3 + x1x2x3` |
| 2 | `0x0679` | 384 | 7 | 4 | `-1` | 2 | 2 | 1 | `2/4` | `7` | `5/2` | **`1P`** | `1 + x0 + x1 + x0x2 + x1x2 + x0x1x2 + x3 + x0x1x2x3` |
| 3 | `0x0693` | 384 | 6 | 3 | `-1` | 2 | 2 | 1 | `1/5` | `3` | `5/4` | `1W` | `1 + x1 + x0x2 + x3 + x0x3 + x1x2x3` |
| 4 | `0x0697` | 384 | 7 | 4 | `-1` | 2 | 2 | 1 | `2/4` | `7/2` | `7/4` | `1W` | `1 + x0x1 + x0x2 + x1x2 + x0x1x2 + x3 + x0x3 + x1x3 + x0x1x3 + x0x1x2x3` |
| 5 | `0x069f` | 48 | 8 | 2 | `0` | 2 | 2 | 1 | `3/3` | `2` | `1` | `1W` | `1 + x0x2 + x1x2 + x3 + x0x3 + x1x3` |
| 6 | `0x06b9` | 384 | 7 | 4 | `-1` | 2 | 2 | 1 | `2/4` | `4` | `3/2` | **`1P`** | `1 + x0 + x1 + x0x2 + x0x1x2 + x3 + x1x2x3 + x0x1x2x3` |
| 7 | `0x06f9` | 96 | 8 | 2 | `0` | 2 | 2 | 1 | `3/3` | `3` | `1` | **`1P`** | `1 + x0 + x1 + x0x2 + x1x2 + x3` |
| 8 | `0x166b` | 64 | 8 | 3 | `0` | 2 | 2 | 1 | `3/3` | `7` | `1` | **`1P`** | `1 + x1 + x0x1 + x2 + x0x2 + x0x1x2 + x3 + x0x3 + x0x1x3 + x0x2x3` |
| 9 | `0x1681` | 32 | 5 | 4 | `-1` | 2 | **3** | **0** | `0/6` | `5` | `9/4` | `1W` | `1 + x0 + x1 + x0x1 + x2 + x0x2 + x1x2 + x3 + x0x1x3 + x0x2x3 + x1x2x3 + x0x1x2x3` *(sym `\|u\|∈{1,4}`)* |
| 10 | `0x1683` | 192 | 6 | 3 | `-1` | 2 | 2 | **1** | `1/5` | `7/2` | `2` | `1W` | `1 + x1 + x2 + x1x2 + x0x1x2 + x3 + x0x3 + x1x2x3` *(corrected from 4D!)* |
| 11 | `0x1687` | 384 | 7 | 4 | `-1` | 2 | 2 | 2 | `2/4` | `7/2` | `3/2` | `1W` | `1 + x0x1 + x2 + x3 + x0x3 + x1x3 + x0x1x3 + x0x1x2x3` |
| 12 | `0x1689` | 128 | 6 | 3 | `-1` | 2 | 2 | 1 | `1/5` | `5` | `5/2` | **`1P`** | `1 + x0 + x1 + x2 + x0x2 + x1x2 + x0x1x2 + x3 + x0x2x3 + x1x2x3` |
| 13 | `0x168b` | 384 | 7 | 4 | `-1` | 2 | **3** | **0** | `2/4` | `5` | `7/4` | **`2P`** | `1 + x1 + x0x1 + x2 + x1x2 + x3 + x0x3 + x0x1x3 + x1x2x3 + x0x1x2x3` |
| 14 | `0x1697` | 64 | 8 | 3 | `0` | 2 | 2 | 3 | `3/3` | `5/2` | `3/2` | `1W` | `1 + x0x1 + x0x2 + x1x2 + x0x1x2 + x3 + x0x3 + x1x3 + x0x1x3 + x2x3 + x0x2x3 + x1x2x3` |
| 15 | `0x1698` | 192 | 6 | 3 | `-1` | 2 | 2 | 1 | `1/5` | `7/2` | `3/2` | `1W` | `x0x1 + x2 + x0x2 + x1x2 + x0x1x2 + x0x3 + x1x3 + x0x1x3 + x0x2x3 + x1x2x3` |
| 16 | `0x1699` | 384 | 7 | 4 | `-1` | 2 | 2 | 2 | `2/4` | `4` | `7/4` | `1W` | `1 + x0 + x1 + x3 + x2x3 + x0x1x2x3` |
| 17 | `0x169a` | 768 | 7 | 4 | `-1` | 2 | 2 | 1 | `2/4` | `7/2` | `5/4` | `1W` | `x0 + x2 + x1x2 + x1x3 + x1x2x3 + x0x1x2x3` |
| 18 | `0x169b` | 384 | 8 | 3 | `0` | 2 | 2 | 1 | `3/3` | `7/2` | `7/4` | `1W` | `1 + x1 + x0x1 + x0x2 + x0x1x2 + x3 + x0x3 + x0x1x3 + x2x3 + x0x2x3` |
| 19 | `0x169e` | 192 | 8 | 3 | `0` | 2 | 2 | 1 | `3/3` | `5/2` | `1` | `1W` | `x0 + x1 + x0x1 + x2 + x0x1x2 + x0x1x3` |
| 20 | `0x16a9` | 192 | 7 | 4 | `-1` | 2 | 2 | 2 | `2/4` | `7` | `11/4` | **`2P`** | `1 + x0 + x1 + x2 + x1x2 + x3 + x1x2x3 + x0x1x2x3` |
| 21 | `0x16ad` | 384 | 8 | 3 | `0` | 2 | 2 | **1** | `3/3` | `5` | `2` | **`2P`** | `1 + x0 + x0x1 + x2 + x0x1x2 + x3 + x1x3 + x0x1x3` *(corrected from 4D!)* |
| 22 | `0x16e9` | 64 | 8 | 3 | `0` | 2 | 2 | 3 | `3/3` | `7` | `3` | **`3P`** | `1 + x0 + x1 + x2 + x0x1x2 + x3` |
| 23 | `0x1796` | 64 | 8 | 3 | `0` | 2 | 2 | 1 | `3/3` | `3` | `1` | **`1P`** | `x0 + x1 + x2 + x3 + x0x3 + x1x3 + x0x1x3 + x2x3 + x0x2x3 + x1x2x3` |
| 24 | `0x18e7` | 32 | 8 | 2 | `0` | 2 | 2 | 3 | `3/3` | `2` | `3/2` | `1W` | `1 + x0x1 + x2 + x0x2 + x1x2 + x3` |
| 25 | `0x19e1` | 96 | 7 | 4 | `-1` | 2 | **3** | **0** | `2/4` | `3` | `2` | `1W` | `1 + x0 + x1 + x0x1 + x2 + x0x1x3 + x2x3 + x0x1x2x3` |
| 26 | `0x19e3` | 192 | 8 | 3 | `0` | 2 | 2 | 1 | `3/3` | `3` | `3/2` | `1W` | `1 + x1 + x2 + x0x2 + x0x1x2 + x0x3 + x2x3 + x0x2x3` |
| 27 | `0x19e6` | 192 | 8 | 3 | `0` | 2 | 2 | 3 | `3/3` | `3` | `2` | `1W` | `x0 + x1 + x0x1x2 + x3` |
| 28 | **`0x1be4`** | **96** | 8 | 2 | **`1`** | 2 | 2 | 1 | `3/3` | `2` | `1` | `1W` | `x1 + x0x1 + x0x2 + x3` *(Twisted MUX-XOR $P_4$; resists 2-cycle!)* |
| 29 | **`0x1ee1`** | **48** | 8 | 2 | **`1`** | 2 | 2 | 3 | `3/3` | `3` | `2` | `1W` | `1 + x0 + x1 + x0x1 + x2 + x3` *(Goldreich $P_4$; 2-cycle $\to$ $B_2$!)* |

---

## Probe 1B & Probe 2 Summary — Stretch Phase Map & Live Pure-$\mathbb{Q}$ Verification

### Complete `NC⁰_4` Stretch & Coverage Ladder (All `65,536` Predicates / `222` NPN Orbits)

| Regime / Generator Family | Orbits | Predicates (`%`) | Deterministic Pure-$\mathbb{Q}$ `AVOID` Stretch | Mechanism / Wall |
| :--- | :---: | :---: | :--- | :--- |
| **UAC (incl. `XOR_4` `0x6996`)** | `52` | `7,224` (`11.02%`) | **EXACT $N = m + 1$** | Affine-Hyperplane Peeling (Track 73) |
| **All `deg_± <= 2` (incl. `0x1bd8`, `0x17e8`)** | `181` | `57,574` (`87.85%`) | **$N \ge 54 L^2(m + 1)$** ($L \le 19$) | Pure-$\mathbb{Q}$ Gershgorin-BSS (Track 73) |
| **Worst-Case Linear Union** | **`193`** | **`58,944` (`89.94%`)** | **$N \ge 19{,}495 m + 19{,}494$** | UAC + Gershgorin-BSS (all `65` `AI=1` orbits covered!) |
| **`+` Subfamily 11a (`7` Single-Pin)** | **`200`** | **`60,448` (`92.24%`)** | **$N = 108 L^2 (m + 1)$** (polarity-balanced) | **Opposite-Polarity Pin Pairing (`Thm 11B-1B`)**; unsigned $\to$ `RPP` |
| **`+` Subfamily 11b (`4` Multi-Pin)** | **`204`** | **`61,472` (`93.80%`)** | **$N = O(L^3 W_{\max}^2 m \log m)$** ($0 \in \operatorname{conv}(\ell_i)$) | **Global LP Cancellation + $\Phi_{D, p}$ (`Thm 11B-1B`)** |
| **Random Goldreich $P_4$ (`0x1ee1`)** | `1` | `48` (`0.07%`) | **$N = O(m^{3/2})$ (ZERO $\log m$!)** | **2-Cycle Bent-Quad $B_2$ ($L=7$) + Gershgorin-BSS (`Thm 11B-2C`)** |
| **Bounded-Co-Degree `100%` `NC⁰_4`** | **`222`** | **`65,536` (`100%`)** | **$N = O(L_3^2 \sqrt{\tau_0} \, m^{3/2} \log m)$** | **Pure-$\mathbb{Q}$ $\Phi_{D, p}$ Cross-Split Kikuchi (`Thm 11B-2A`)** |
| **Worst-Case Arbitrary `100%` `NC⁰_4`** | **`222`** | **`65,536` (`100%`)** | **$N = O(m^{3/2} (\log m)^{3/2})$** | **Heavy-Pair Lift + Weighted $\Phi_{D, p}$ Kikuchi (`Thm 11B-2A`)** |

### Live Pure-$\mathbb{Q}$ Verification Scorecard (`probe_alien11b.py` on Core 3)

| Test Family & Orbit | Parameters | Stretch Ratio | Certification Mode | Exhaustive Hits |
| :--- | :--- | :--- | :--- | :---: |
| **Subfamily 11a (`0x06f9`)** | $m = 10, N = 60$ (`30` pairs) | `6.0 m` | **EXACT `Q-LDLᵀ`** ($u = 0.4191$) | **`0 / 1,024`** |
| **Subfamily 11a (`0x0369`)** | $m = 10, N = 160$ (`80` pairs) | `16.0 m` | **EXACT `Q-LDLᵀ`** ($u = 0.2021$) | **`0 / 1,024`** |
| **Subfamily 11a (`0x1689`)** | $m = 10, N = 360$ (`180` pairs) | `36.0 m` | **EXACT `Q-LDLᵀ`** ($u = 0.0891$) | **`0 / 1,024`** |
| **Subfamily 11b (`0x168b`, `e_AL=3`)** | $m = 10, N = 320$ ($\sum L_i \equiv 0$) | `32.0 m` | **EXACT `Q-LDLᵀ`** ($u = 0.0811$) | **`0 / 1,024`** |
| **Subfamily 11b (`0x16e9`, `3P`)** | $m = 10, N = 120$ ($\sum L_i \equiv 0$) | `12.0 m` | **EXACT `Q-LDLᵀ`** ($u = 0.2322$) | **`0 / 1,024`** |
| **2-Cycle Bent-Quad (`0x1ee1`)** | $m = 10, N = 280$ (`126` cycles) | `8.85 m^{1.5}` | **EXACT `Q-LDLᵀ`** ($B_2, L = 7$) | **`0 / 1,024`** |
| **ZERO-FLOAT Kikuchi (`0x1be4`)** | $m = 8, N = 60$ (**$< m^2 = 64$!**) | **`2.65 m^{1.5}`** | **100% Pure-`Fraction` + `Q-LDLᵀ`** | **`0 / 256`** |
| **Kikuchi (`0x1ee1` / `0x169a` / `0x1681`)** | $m = 8, N = 120 / 100 / 160$ | `5.30 / 4.42 / 7.07 m^{1.5}` | **EXACT `Q-LDLᵀ`** | **`0 / 256`** |
| **Kikuchi (`0x1be4` / `0x1ee1`)** | $m = 12, N = 110$ (`<144`) / `220` | **`2.65`** / `5.29 m^{1.5}` | **EXACT `Q-LDLᵀ` / `Q-Cong-Gersh`** | **`0 / 4,096`** |
| **Sub-$m^2$ Kikuchi (`0x1be4`)** | $m = 16, N = 175$ (**`0.684 m^2`**) | **`2.73 m^{1.5}`** | **EXACT `Q-Cong-Gersh` (`m2=1, mK=1`)** | Certified (`R_2, R_K ≻ 0`) |
| **Sub-$m^2$ Kikuchi (`0x169a`, `deg=4`)** | $m = 16, N = 250$ (**`0.977 m^2`**) | **`3.91 m^{1.5}`** | **EXACT `Q-Cong-Gersh` (`m2=1, mK=1`)** | Certified (`R_2, R_K ≻ 0`) |
| **Sub-$m^2$ Kikuchi (`0x1be4`)** | $m = 20, N = 260$ (**`0.650 m^2`**) | **`2.91 m^{1.5}`** | **EXACT `Q-Cong-Gersh` (`m2=1, mK=1`)** | Certified (`R_2, R_K ≻ 0`) |

*Theoretical vs. Empirical Constant Note:* Our universal worst-case Theorem 11B-2A schedule (`L = 7, L_3 = 3`) satisfies ALL exact rational inequalities across $m = 16 \dots 4096$ with asymptotic ratio $\approx 1.34 \times 10^7 \, m^{3/2} (\ln m)^{3/2}$ (and $\approx 1{,}900 \, m^{3/2} \ln m$ for bounded-co-degree $\tau = 2$ on `0x1be4`), whereas live exact-$\mathbb{Q}$ certified avoidance succeeds already at $N \approx 2.65\text{–}3.91 \, m^{1.5}$ (strictly below $m^2$ from $m = 8$ onward!).

---

## Probe 3 Audit — Siegenthaler, `MST06`, `AL16`, & The Exact Demi-Bits / $\mathbf{E}^{\mathbf{NP}}$ Wall

### Complete `NC⁰_4` Siegenthaler Census (`222` Orbits = `65,536` Predicates)

| ANF Degree $d$ | Unbalanced ($t = -1$) | $0$-Resilient ($t = 0$) | $1$-Resilient ($t = 1$) | $2$-Resilient ($t = 2$) | $3$-Resilient ($t = 3$) | Siegenthaler Bound ($d + t \le 3$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`0`** | `1` (`2`) | `0` | `0` | `0` | `0` | Constant (`UAC`) |
| **`1`** | `0` | `1` (`8`) | `1` (`12`) | `1` (`8`) | `1` (`2`) | Affine (`UAC`, $N = m+1$) |
| **`2`** | `10` (`1,176`) | `9` (`640`) | **`4` (`200`)** | **`0`** | **`0`** | **`0x1bd8`(24), `0x17e8`(32) in `PTF_2`; `0x1ee1`(48), `0x1be4`(96) in core!** |
| **`3`** | `63` (`18,720`) | `41` (`12,000`) | **`0`** | **`0`** | **`0`** | ZERO $1$-resilient cubics! |
| **`4`** | `90` (`32,768`) | **`0`** | **`0`** | **`0`** | **`0`** | ZERO balanced degree-$4$ predicates! |

### Sharp Verdict on the Cryptographic Boundary (`Theorem 11B-3B` & `Theorem 11B-3C`)
1. **Does `NC⁰_4` have ANY secure superlinear PRG?** **NO!** By Siegenthaler ($d + t \le 3$), no nonlinear 4-bit predicate is $2$-resilient. Both nonlinear $1$-resilient core orbits (`0x1ee1` and `0x1be4`) have weight-$2$ Walsh coefficient $\pm 1/2$, so **`MST06` 2-XOR $L$-cycles** ($L = \lceil 1/\delta \rceil$) break BOTH as $2$-sided PRGs at every superlinear stretch $N = m^{1 + \delta}$ ($\delta > 0$) with constant bias $2^{-L} = \Omega(1)$. The true `NC⁰` PRG wall starts at **`NC⁰_5`** (Goldreich $P_5$, $t = 2$, $\deg_{\pm} = 4$).
2. **Does `NC⁰_4` have candidate DEMI-BIT generators below $m^{3/2}$?** **YES — EXACTLY `2` ORBITS (`144 / 65,536 = 0.2197%`): `0x1ee1` (`48`) and `0x1be4` (`96`)!**
   - All other `27 / 29` surviving orbits (`6,448 / 6,592` predicates: `15` unbalanced [`4,672`] $\cup$ `12` balanced $0$-resilient [`1,776`]) are **100% destroyed as demi-bit generators at linear stretch $N = O(m)$** — both in the signed model (`min_gap = 1/8`) AND in the unsigned model (**`432 / 432` input-negation variants certified strictly positive over $\mathbb{Q}$ via `<= 7`-leaf de Casteljau Bernstein subdivision**, universal gap $\ge 0.003409$!).
   - On `0x1ee1` and `0x1be4`, `MST06` $L$-cycles CANNOT break 1-sided demi-bits / `AVOID` below $m^{3/2}$ because $B_L = \bigoplus_{r=1}^L u_{2r-1} u_{2r}$ has exact $\deg_{\pm}(B_L) = L$, requiring $m^{L/2}$ cycles $\iff (N/m)^L \ge m^{L/2} \iff \mathbf{N \ge m^{3/2}}$ for every $L \ge 2$! And `AL16` ($\mathrm{AI} = e_{\mathrm{AL16}} = 2$) stalls at $\Theta(m^2)$ linearization.
   - By `KikuchiAvoidFloor.demiBits_blocks_searchNP_avoid` (Ren–Wang–Zhong ITCS '26) and `Blueprint4_AvoidToCircuitLB`, beating $m^{3/2 - \varepsilon}$ deterministic poly-time `AVOID` on **`0x1ee1`** or **`0x1be4`** breaks `NC⁰_4` demi-bits and proves $\mathbf{E}^{\mathbf{NP}} \not\subset \mathrm{P}/\mathrm{poly}$!

---

## Top 3 Unconditional, Zero-Sorry-Ready Lean 4 Formalization Targets

1. **Target #1 (Headline Track 73 Upgrade — ~220 LOC over `ℚ`, Zero Square Roots!):**
   **The `18`-vs-`11` Linear-Offset Quadratic Dichotomy & Polarity-Balanced `92.24%` Linear `NC⁰_4` `AVOID` (`Theorems 11B-1A–1C`)**, certifying:
   - All `65` `AI = 1` orbits $\subseteq \mathrm{UAC} \cup \mathrm{PTF}_2$, exact `AI = 2` on all `29` survivors, and exact `4`-way equivalence for the `3` `e_AL16 = 3` orbits (`0x1681, 0x168b, 0x19e1`, fixing Alien 7A's `0x1683`/`0x16ad` dual count!);
   - Exact `18` one-wise-uniform Farkas duals (+ **Markov Tree-Gluing Multi-Gate Degree-2 Barrier**!) vs. `7` single-pin `(Q, L)` certificates pushing Track 73's pure-$\mathbb{Q}$ Gershgorin-BSS from `58,944 / 65,536` (`89.94%`) to **`60,448 / 65,536` (`92.24%`)** on polarity-balanced generators!
2. **Target #2 (First Machine-Checked Pure-$\mathbb{Q}$ Universal `100%` `NC⁰_4` Subquadratic `AVOID` — ~300 LOC over `ℚ`!):**
   **Exact Rational Congruence-Gershgorin PD Certification + Universal `100%` `NC⁰_4` Kikuchi `AVOID` (`Theorems 11B-2A–2C`)**, formalizing:
   - The `2`-line pure-$\mathbb{Q}$ `Congruence-Gershgorin` theorem ($U_q R_q U_q^\top$ strictly diagonally dominant $\implies R_q \succ 0$), immediately certifying our concrete sub-$m^2$ `0x1be4` (`m = 8, N = 60 < 64`) and `0x1ee1` 2-cycle bent-quadratic (`Q_{B_2}, L = 7`) certificates in the Lean kernel with ZERO square roots;
   - The exact closed-form `0x1be4` degree-$3$ Fourier identity AND the `0x1ee1` (`B_2`, `PTF_2`, $L = 7$) vs. `0x1be4` (`C_2`, $\deg_{\pm} = 3$) 2-cycle separation!
3. **Target #3 (Complete Machine-Checked `NC⁰_4` Siegenthaler + Exact Bernstein Demi-Bit Destruction — ~180 LOC over `ℚ`!):**
   **Siegenthaler `222`-Orbit Census & `432 / 432` Rational de Casteljau Bernstein Positivity (`Theorems 11B-3A–3C`)**, certifying in pure rational arithmetic that all `27 / 29` non-$1$-resilient surviving orbits (`6,448 / 6,592` tables, signed AND unsigned) have universal linear-channel demi-bit gap $\ge 0.003409$, isolating **`0x1ee1` (`48`) and `0x1be4` (`96`)** as the exact `0.2197%` irreducible `NC⁰_4` demi-bit core!
