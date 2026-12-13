# Track 5 — Phase 2 Frontier Sketch: Climbing Into Depth-3.5 `AC⁰[2]`-Frege (5B) & Escaping Single-Cut Walls (5A)

> **Status:** Live overnight Phase 2 frontier push (isolated cleanly inside `phase2_ac02_frege_and_multicut/`; Phase 1 files untouched while Sign-Off #3 runs).
> **Scripts (both single-threaded, `python3 -B`, exact $\mathbb{F}_2$ core algebra):**
> - [`eraser_2a_pang_engine_vs_depth35.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/eraser_2a_pang_engine_vs_depth35.py) (`3.49s`) $\to$ [`eraser_2a_results.json`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/eraser_2a_results.json)
> - [`eraser_2b_multicut_and_affine_degree.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/eraser_2b_multicut_and_affine_degree.py) (`5.88s`) $\to$ [`eraser_2b_results.json`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/eraser_2b_results.json)

---

## 1. Track 5B Phase 2 — How Braun & Pang Cracked `Res(⊕)` / `Res(PC_r)`, and the Exact Wall Stopping Depth-3.5 `AC⁰[2]`-Frege

### 1.1 The Dec 2026 `AC⁰[2]`-Frege Ladder (Verified Literature Dissection)

Now that General-DAG `Res(⊕)` is settled, here is the exact 4-rung staircase up to full constant-depth **`AC⁰[2]`-Frege**:

| Rung | Proof System & Line Shape | Late-2026 Status | Key Papers & Exact Mechanism |
|---|---|---|---|
| **Rung 1** | **`Res(⊕)`** ($\bigvee\bigoplus$ — clauses of linear equations, $r=1$) | **SOLVED** ($\exp$) | **Braun** (`arXiv:2609.23015`, Sept 2026; v2 Nov 3, 2026, Lean-verified $2^{\Omega(n/\log^2 n)}$ on bit-PHP via common-multiplier / extension elimination + chessboard homology); **Pang** (`arXiv:2610.00837`, Oct 2026, Cor. 1.3: linear PC deg $\implies \exp(\Omega(D^2/n))$ DAG size); **Alekseev et al.** (`ECCC TR26-316`, Nov 2026: semantic $\Sigma\Pi\Sigma$-PC). |
| **Rung 2** | **`Res(PC_r)`** ($\bigvee\bigoplus\bigwedge^{[r]}$ — clauses of degree-$\le r$ polynomials) | **SOLVED** for $r = O(1)$ and up to $r = (\log n)^{3/2}$ | **Pang (`arXiv:2610.00837`)** handles constant $r$ via Braun's **common-multiplier** framework + inference-preserving **Razborov–Smolensky (RS)** approximation without extension variables, bounding errors by **ranks of multiplication maps** $M_E$ induced by error-witness polynomials modulo bounded-degree `PC` consequences! **Alekseev–Gryaznov–Pitassi–Robere–Shekhovtsov–Tzameret** (*Progress on `AC⁰[2]`-Frege Lower Bounds*, late 2026) push `Res(PC_r)` to $r = (\log n)^{3/2}$ via small-majority substitution + **CHLLTV** correlation bounds ($\mathrm{Corr}(\bigoplus_{i=1}^k \mathrm{MAJ}_\ell, \text{deg-}d) \le (4d/\sqrt{\ell})^k$). |
| **Rung 3** | **Depth-3.5 `AC⁰[2]`-Frege** (`DNF(PC_b)` = $\bigvee\bigwedge\bigoplus\bigwedge^{[b]}$ — clauses of `AND`s of degree-$\le b$ polynomials) | **SOLVED ONLY UP TO $b = o(\sqrt{\log n})$** | **Alekseev et al.** (*Progress on `AC⁰[2]`-Frege Lower Bounds*) thread a **second level** of RS approximation through syntactic rules. (Separately, **`TR26-316`** proves superpolynomial bounds for semantic $\Sigma\Pi\Sigma\Pi$-PC and a depth hierarchy for depth-$d$ `AC⁰[2]`-Frege using depth-dependent hard formulas.) |
| **Rung 4** | **BKZ Normal Form $\equiv$ Full `AC⁰[2]`-Frege** ($\bigvee\bigwedge\bigoplus\bigwedge^{[b]}$ with $b = (\log n)^{O(1)}$, quasipoly size) | **WIDE OPEN!** | By **Buss–Kołodziejczyk–Zdanowski (2015)**, any poly-size (or quasipoly-size) constant-depth `AC⁰[2]`-Frege proof reduces to Rung 3 with **$b = (\log n)^{O(1)}$**. The ENTIRE remaining gap to full `AC⁰[2]`-Frege is scaling $b$ from **$o(\sqrt{\log n}) \longrightarrow (\log n)^{O(1)}$**! |

### 1.2 Plain-English Coffee Picture of Braun–Pang's "Common-Multiplier" Trick (Why It Beat the 30-Year Roadblock!)

Why couldn't anyone turn Razborov–Smolensky (`RS`) approximations into DAG `Res(⊕)` lower bounds for 30 years?
Because in a deep DAG, every inference step (`res` or `lin`) creates a tiny **leak / discrepancy polynomial $E_u(x)$** where the low-degree RS approximations don't quite match the exact inference rule. If you try to patch those leaks locally step-by-step, the polynomial degree explodes exponentially with DAG depth!

**Braun & Pang's gorgeous shortcut ("One Shared Mute Button"):**
Work inside the quotient vector space $V_D = \mathbb{F}_2[x]_{\le D} / I_{\le D}$ of polynomials modulo all degree-$\le D$ `PC` consequences of the axioms (which is **nonzero** because the formula has high `PC` degree $D$). Instead of patching each step's error $E_u$ locally, look for **ONE nonzero "common multiplier" polynomial $h \in V_{D_0} \setminus \{0\}$** that **silences EVERY error simultaneously**:
$$h \cdot E_u \;\equiv\; 0 \pmod{I_{\le D}} \qquad \text{for every proof step } u = 1, \dots, S!$$
If such an $h$ exists, you multiply the ENTIRE approximated proof by $h$ from start to finish: every step's error vanishes cleanly at **zero degree growth with DAG depth**, until the final empty clause (`1`) outputs $h \cdot 1 = h \in I_{\le D}$ — **contradiction**! And when does a nonzero $h$ exist? Whenever the **sum of ranks of the error multiplication maps** $M_{E_u} : V_{D_0} \to V_D$ ($g \mapsto E_u \cdot g$) stays below $\dim(V_{D_0})$:
$$\sum_{u=1}^S \mathrm{rank}\!\left(M_{E_u} : V_{D_0} \to V_D\right) \;<\; \dim(V_{D_0}) \implies \exists\, h \in \bigcap_{u=1}^S \ker(M_{E_u}) \setminus \{0\}!$$

### 1.3 Live Eraser Test 2A: Watching Pang's Engine Work on Rungs 1–2 and Crack on Rung 3!

We built an exact $\mathbb{F}_2$ miniature of Pang's quotient space $V_D = \mathbb{F}_2[x]_{\le D}/I_{\le D}$, Razborov–Smolensky approximators, and multiplication maps $M_E$ in [`eraser_2a_pang_engine_vs_depth35.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/eraser_2a_pang_engine_vs_depth35.py) (`3.49s`):

#### Finding 1 — Exact `PC` Degree Controls (Wall vs. Fence Check, Exp 1):
- `Tseitin_K4` ($n=6$): `PC_deg = 1` ($\dim V_1 = 0$ — linear algebra kills it immediately!).
- `Tseitin_Tri ∘ IP_1` ($n=6$, quadratic pins $u_0v_0 + u_1v_1 = 0$, etc.): **`PC_deg = 2`** ($\dim V_1 = 7$, $\dim V_2 = 0$ — confirms the **Wall**: quadratic `Res(PC_2)` kills `Tseitin ∘ IP_1` at degree 2!).
- `PHP_3^2` ($n=6$), `Goldreich4_m5` (target `21`), `Goldreich4_m6` (`36`), `Goldreich4_m8` (`1`): **`PC_deg = 3`** ($\dim V_2 = 13, 10, 15, 21$ respectively).
- `Goldreich5_m8` (`1`) and `Goldreich5_m9` (`2`, cubic pins): **`PC_deg = 4`** ($\dim V_3 = 84$).

#### Finding 2 — Why Rung 2 (`Res(PC_2)`) Survives Cleanly While Rung 3 (`DNF(PC_b)`) Loses One-Sidedness! (Exp 2, $n=8$, 40 trials, seed 42):

| Level & Line Shape | RS Degree Bound (Obs) | **False Negatives** on Falsifiers | **False Positives** on Satisfiers |
|---|---:|---:|---:|
| **Rung 1: `Res(⊕)`** ($r=1, w=5, t=1,2,3$) | `1, 2, 3` (`1, 2, 3`) | **`0.0%` (`0/344`, `0/320`, `0/320`)** | `48.3% → 23.2% → 11.3%` ($\approx 2^{-t}$) |
| **Rung 2: `Res(PC_2)`** ($r=2, w=5, t=1,2,3$) | `2, 4, 6` (`2, 4, 6`) | **`0.0%` (`0/336`, `0/354`, `0/323`)** | `49.8% → 26.4% → 11.6%` ($\approx 2^{-t}$) |
| **Rung 3: `DNF(PC_1)`** ($b=1, W=6, M=4, t_1 \times t_2 = 1\times 2, 2\times 2, 3\times 2$) | `2, 4, 6` (`2, 4, 6`) | **`75.1% → 63.5% → 41.4%`!!** | `25.2% → 25.4% → 22.3%` |
| **Rung 3: `DNF(PC_2)`** ($b=2, W=6, M=4, t_1 \times t_2 = 1\times 2, 2\times 2, 3\times 2$) | `4, 8, 12` (`4, 8, 8`) | **`73.7% → 59.1% → 42.0%`!!** | `25.7% → 27.5% → 23.6%` |

- **Look at Rung 1 $\to$ Rung 2:** Even for **quadratic** clauses (`Res(PC_2)`), at any satisfying input ($\exists j,\, q_j(x) = 1$), a random linear combination $\sum_j \alpha_j q_j(x)$ is STILL a nonzero linear functional of $\alpha$, so it equals `0` with exact probability **`1/2`** — and on every falsifier ($\forall j,\, q_j(x) = 0$), **false negatives are identically `0.0%`**! One-sided exactness stays 100% intact; lifting $r=1 \to 2$ ONLY pays linearly in RS degree ($r \cdot t$)! *(And by Pang `arXiv:2610.00837`, linear `PC` degree — as in our hard `Goldreich4` family — already resists `Res(PC_r)` for constant $r$!)*
- **Look at Rung 2 $\to$ Rung 3 (`DNF(PC_b)` = $\bigvee_{i=1}^W \bigwedge_{j=1}^M (p_{ij} = 0)$):** Adding ONE inner `AND` layer triggers a **double catastrophe**:
  1. **Multiplicative degree blowup ($b \cdot t_1 \cdot t_2$):** Inner `AND` uses $t_1$ factors (deg $b \cdot t_1$), outer `OR` multiplies $t_2$ of them (deg $b \cdot t_1 \cdot t_2$).
  2. **False-negative poisoning (loss of one-sidedness!):** On a true falsifier (every inner `AND` is `0`), each inner RS approximator misfires with prob $2^{-t_1}$; across $W = 6$ terms, `1 - (1 - 2^{-t_1})^6` misfires (`55%` at $t_1 = 3$), and the outer $t_2 = 2$ RS layer drops `75%` of those — matching our observed **`41.4%`** dead-on! Keeping false negatives small forces **$t_1 > \log_2 W$**, turning degree into **$b \cdot (\log S)^2$**!

#### Finding 3 — Exact Multiplication-Map Kernel Decay Law by Degree $r$ (Exp 3 & 3B):
Testing exact multiplication maps $M_{1 + P} : \mathbb{F}_2[x]_{\le D_0} \to \mathbb{F}_2[x]_{\le D_0 + r}$ on $n = 8$ (15 random exact-degree-$r$ polynomials each, seed `99`) exposed the **exact algebraic tax of higher degree $r$**:

| Domain $D_0$ ($\dim$) | $r = 1$ (Linear) `rk` (`ker`) | $r = 2$ (Quadratic) `rk` (`ker`) | $r = 3$ (Cubic) `rk` (`ker`) |
|---|---:|---:|---:|
| $D_0 = 1$ (`9`) | `8.0` (**`1.0`** $= \binom{8}{\le 0}$) | `9.0` (**`0.0`** — ZERO kernel!) | `9.0` (**`0.0`** — ZERO kernel!) |
| $D_0 = 2$ (`37`) | `29.0` (**`8.0`**) | `36.0` (**`1.0`** $= \binom{8}{\le 0}$) | `37.0` (**`0.0`** — ZERO kernel!) |
| $D_0 = 3$ (`93`) | `64.0` (**`29.0`**) | `84.0` (**`9.0`** $= \binom{8}{\le 1}$) | `92.0` (**`1.0`** $= \binom{8}{\le 0}$) |
| $D_0 = 4$ (`163`, $\ge n/2$) | `99.0` (`64.0`) | `118.7` (`44.3` $> 37$) | `124.6` (`38.4` $> 9$) |

And for multi-factor RS products $\prod_{\ell=1}^t (1 + P_\ell)$ at $D_0 = 3$ ($\dim = 93$):
- **$r = 1$ (`Res(⊕)`):** exact ranks **`64`** ($t=1$, deg 1) $\to$ **`42`** ($t=2$, deg 2) $\to$ **`26`** ($t=3$, deg 3) — matching **$\binom{8 - t}{\le 3}$ to the exact integer** (`64, 42, 26`)! At $D_0 = t = D/2$, $\binom{n - t}{\le D_0}/\binom{n}{\le D_0} \le \exp(-\Omega(D^2 / n))$ — literally reproducing Pang's exact $\exp(\Omega(D^2/n))$ exponent!
- **$r = 2$ (`Res(PC_2)`):** at **the exact same degree 2** ($t=1$), generic quadratic rank is **`83.3/93` (`89.6%`)** vs. **`42/93` (`45.2%`)** for $r = 1$; at degree 4 ($t=2$), **`62.2/93` (`66.8%`)** vs. **`15/93` (`16.1%`)**!
- **Why?** When $D_0 < n/2$, the annihilator of $(1 + P)$ inside $\mathbb{F}_2[x]_{\le D_0}$ is just $P \cdot \mathbb{F}_2[x]_{\le D_0 - r}$ of dimension **$\binom{n}{\le D_0 - r}$** — a relative kernel fraction of only **$\approx (D_0 / n)^r$** (decaying **exponentially** in $r$!). That is why pushing `Res(PC_r)` beyond constant $r$ (let alone two-level `DNF(PC_b)` with effective degree $b \cdot t_1 \cdot t_2$) hits an exponential kernel-starvation wall unless you inject a stronger correlation engine (like Alekseev et al.'s `MAJ` substitution + CHLLTV)!

#### Track 5B Phase 2 — Walls vs. Fences Verdict
- **WALL (Real Law):** `Tseitin ∘ IP_1` genuinely collapses to `PC_deg = 2` (so `Res(PC_2)` solves it easily); AND naive 2-level Razborov–Smolensky on `DNF(PC_b)` genuinely loses one-sided exactness (`FN = 41%–75%` unless $t_1 > \log W$) and suffers multiplicative degree $b \cdot t_1 \cdot t_2$ + $(D_0/n)^r$ kernel decay in the ambient low-degree polynomial space.
- **CLIMBABLE FENCE (The Live Frontier!):** Scaling depth-3.5 `AC⁰[2]`-Frege ($\bigvee\bigwedge\bigoplus\bigwedge^{[b]}$) from $b = o(\sqrt{\log n})$ to the BKZ normal-form threshold $b = (\log n)^{O(1)}$ does NOT face any known counterexample on hard CNFs (`Goldreich4`, bit-PHP, `Count_3`). The fence is specifically **how to measure error-witness rank for a 2-layer `AND`-of-degree-$b$ formula WITHOUT collapsing both layers into one naive degree-$b t_1 t_2$ polynomial** (e.g., keeping the inner $\bigwedge_j$ inside a structured ideal / non-polynomial representation, or sharpening CHLLTV-style correlation inside a common-multiplier quotient!).

---

## 2. Track 5A Phase 2 — Trying to Escape Astra's `O(N)` Single-Cut `IP_h` Wall via Multi-Cut & Global Algebraic Invariants

In Phase 1, Astra's acyclic linear-size inner-product control $\mathrm{IP}_h(x, y) = \sum_{t=1}^h x_t y_t \bmod 2$ (`N = 2h`) broke single-cut $\mathbb{Q}$-vs-$\mathbb{F}_2$ rank gap (`26` at $N=10$, `57` at $N=12$ vs `1` and `4` for `ExistsHC`).

In [`eraser_2b_multicut_and_affine_degree.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/eraser_2b_multicut_and_affine_degree.py) (`5.88s`), we stress-tested **two genuinely global / multi-cut invariants** against **EVERY** easy and adversarial $O(N)$-circuit control (`IP_h`, 3-way `IP3_4`, `AND_N`, `Mod3_N`, `Maj_N`, Phase-1 finite trivalent nets, and our 5-bit/6-bit $\chi$-inspired truth-table maps):
- **M1 (EXACT Exhaustive Multi-Cut Entanglement):** Exact `min / median / max` $\mathbb{F}_2$ cut rank across **ALL** `126` ($N=10$) / `462` ($N=12$) balanced bipartitions, PLUS exact `min / mean / max` of $\min(\mathrm{rk}(A|BC), \mathrm{rk}(B|AC), \mathrm{rk}(C|AB))$ across **ALL** `2,100` ($N=10$, $(3,3,4)$) / `5,775` ($N=12$, $(4,4,4)$) balanced 3-way partitions!
- **M2 (Global Algebraic Degree & Affine-Restriction Survival):** Exact global ANF degree & Walsh nonlinearity `NL`, exact exhaustive half-subcube survival at $N=10$ (`8,064` subcubes; `2,000` sampled at $N=12$, seed 42), and `300` sampled uniform random codimension-$N/2$ binary affine subspaces (seed 42).

### 2.1 Exact Results Table ($N = 12$; full $N = 10$ table in [`eraser_2b_results.json`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track5_ghosts_resxor_tensor/phase2_ac02_frege_and_multicut/eraser_2b_results.json))

| Benchmark ($N = 12$) | M1a: Exact All-462 Bal `rk_F2` (`min/med/max`) | M1b: Exact All-5775 3-Way `min` (`g/avg/M`) | M2a: Exact `Deg` / `NL` | M2b: Half-Subcubes `deg` (`%≥2 / %≥3`) | M2c: Random 6D Affine `deg` (`%≥2 / %≥3`) |
|---|---:|---:|---:|---:|---:|
| **`Oct6 ExistsHC` (Target)** | **`17 / 24 / 32`** | **`10 / 12.5 / 14`** | `12` / `0.143` | `3.41` (`70.6% / 70.2%`) | **`5.48` (`100% / 100%`)** |
| `Cube8 ExistsHC` (Target) | `6 / 8 / 8` | `6 / 6.5 / 7` | `12` / `0.019` | `1.44` (`27.6% / 27.6%`) | `4.19` (`73.7% / 73.7%`) |
| `Oct6 ExistsPM` / `2F` ($\in \mathsf{P}$) | `12/24/34` · `14/29/35` | `10/12.7/16` · `8/13.2/15` | `12` · `12` | `3.75` · `3.56` | `5.48` · `5.53` (`100%`) |
| **`IP_6` acyclic $O(N)$ [gap=57]** | **`2 / 6 / 6`** *(DEAD!)* | **`2 / 4.0 / 5`** *(DEAD!)* | **`2`** / `0.492` | `1.92` (`92.5% / 0.0%`) | **`2.00` (`100% / 0.0%`)** |
| **`IP3_4` 3-way $O(N)$** | **`2 / 4 / 4`** *(DEAD!)* | **`3 / 3.6 / 4`** *(DEAD!)* | **`3`** / `0.342` | `2.12` (`84.9% / 35.4%`) | `3.00` (`100% / 100%`) |
| **`AND_12` acyclic $O(N)$** | **`1 / 1 / 1`** *(DEAD!)* | **`1 / 1.0 / 1`** *(DEAD!)* | `12` / `0.000` | **`0.09` (`1.5% / 1.5%`)** | **`0.14` (`2.3% / 2.3%`)** |
| **`Mod3_12` $\mathsf{AC}^0[3]$ $O(N)$** | **`3 / 3 / 3`** *(DEAD on M1!)* | **`3 / 3.0 / 3`** *(DEAD on M1!)* | `11` / `0.333` | **`5.66` (`100% / 100%`)** *(FOOLS M2!)* | **`5.42` (`100% / 100%`)** |
| **`Maj_12` $\mathsf{TC}^0$ $O(N)$** | **`7 / 7 / 7`** *(linear in $N$)* | **`5 / 5.0 / 5`** | `8` / `0.387` | **`4.81` (`98.5% / 98.5%`)** *(FOOLS M2!)* | **`5.18` (`100% / 100%`)** |
| `20-v trivalent net` (finite) | `1 / 2 / 2` | `1 / 1.8 / 2` | `4` / `0.062` | `1.14` (`26.7% / 15.2%`) | `3.51` (`87.7% / 87.3%`) |
| **`6-bit χ map`** (`56` outs, 2-round local!) | **`32 / 39 / 56`** *(CRUSHES M1!)* | **`15 / 15.9 / 16`** *(CRUSHES M1!)* | **`10`** / `0.016` | **`3.96` (`69.5% / 69.5%`)** | **`3.56` (`63.0% / 63.0%`)** |

*(Note: At $N = 10$, `IP_5` has min balanced cut `3` rather than `2` only because $h = 5$ is odd so every 5|5 cut splits at least one $(x_t, y_t)$ pair; `5-bit χ map` similarly beats `G6_10e ExistsHC` on M1: `18/20/24` and 3-way `8/8.0/8` vs. `4/6/7` and `3/4.1/5`, while `Mod3_10` beats it on M2: `Sub = 4.66` vs `1.69`.)*

### 2.2 Track 5A Phase 2 — Brutally Honest Walls vs. Fences Verdict

1. **CLEAN WIN OVER ASTRA'S `IP_h` FOIL:** Both **M1** (all-balanced-cut + 3-way min rank) and **M2** (degree / affine-restriction survival) completely expose `IP_6`, 3-way `IP3_4`, and `AND_12` (`min_bal_rk = 2, 2, 1` vs `17` for `Oct6 HC`; `IP_6` stays stuck at degree `2` with `0%` $\ge 3$!). Combining M1 + M2 ALSO defeats `Mod3_12` (`min_bal_rk = 3`) and `Maj_12` (`7`)!
2. **REAL WALL #1 — `6-bit χ` Exposes the Natural-Proofs Wall in Miniature!** A tiny 2-round local nonlinear `6 → 6` map (`6-bit χ`, honestly noting it is a fixed non-bijective truth table without a trivalent wiring proof, though clearly realizable in $O(N)$ local gates!) **simultaneously** crushes `Oct6 HC` on M1 (`min_bal_rk = 32` vs `17`, 3-way min `15` vs `10`) AND scores high on M2 (`Deg = 10`, `Sub = 3.96`, `Aff = 3.56`)! More generally, under standard cryptographic assumptions (existence of PRFs in $O(N)$ gates / $\mathsf{NC}^1$, **Razborov–Rudich 1997**), **NO** "large + constructive" truth-table pseudorandomness metric (high all-cut rank, high 3-way entanglement, high random-restriction degree) can prove superlinear circuit lower bounds!
3. **REAL WALL #2 — `ExistsPM` & `Exists2F` Match `ExistsHC` on M1 & M2:** Note carefully that for **superlinear** $\Omega(N^{1+\varepsilon})$ bounds, `ExistsPM` is NOT an $O(N)$ counterexample (no $O(N)$ circuit is known for `ExistsPM`!), so high M1/M2 on `ExistsPM` is consistent with $\Omega(N^{1+\varepsilon})$ — it simply shows M1/M2 cannot separate $\mathsf{NP}$ from $\mathsf{P}$.
4. **THE CLIMBABLE FENCE (Why OpenAI's Element Distinctness Bound Didn't Hit This Wall!):** Look at WHY our `6-bit χ` map fooled M1 (`min_bal_rk = 32`), yet is **fundamentally different** from `ExistsHC` or Element Distinctness: `6-bit χ` is a **sparse deterministic graph** (`y = F(x)`, support `64 / 4096`) where fixing the $6$ input bits collapses the output to a single point, AND it only mixes information **locally** (2 rounds, diameter 2) rather than enforcing a **global collision / single-cycle invariant**! To break past OpenAI's $\Omega(N(\log N)^\sigma)$ toward $\Omega(N^{1+\varepsilon})$, an invariant must be **NON-LARGE (target-specific)** — detecting a **global algebraic/topological constraint** (not generic pseudorandomness!) that $O(N)$-gate local expanders/permutations fail.

---

## 3. Two Morning Coffee Intuition Questions for Paul

1. **Track 5B (`AC⁰[2]`-Frege — The Two-Layer Giftwrap Puzzle):**
   Braun & Pang killed `Res(⊕)` and `Res(PC_r)` by finding **one shared "mute button" polynomial $h$** that silences every clause's tiny 1-layer error simultaneously! When you climb ONE floor up to depth-3.5 `AC⁰[2]`-Frege (each line is an `OR` of `AND`s of degree-$b$ equations — like **patchwork quilts sewn from tiny curved tiles**), our Eraser Test 2A showed that approximating BOTH layers at once breaks one-sidedness (`41%–75%` false negatives!) and multiplies degrees ($b \cdot t_1 \cdot t_2$). **Geometric hunch question:** Instead of melting the whole patchwork quilt into one blurry polynomial, could you keep the **inner `AND` tiles exact** (as small algebraic ideals/patches) and only apply the "mute button" to the **seams between tiles** — or does an `OR` of overlapping curved patches let an adversary hide a single shared counterexample inside their intersections?
2. **Track 5A (Beating the 2-Round `χ` Blender Without Hitting Natural Proofs):**
   Your single-cut test was fooled by `IP_h`, and our Phase-2 multi-cut + high-degree test killed `IP_h`, `Mod3`, and `Maj` — **only** to be fooled by a tiny 2-round nonlinear blender (`6-bit χ`, literally a miniature Keccak round!). **Physical hunch question:** A 2-round blender looks maximally tangled across *every* cut and has high algebraic degree, yet it has **zero global memory** (information only travels 2 hops!). What physical test on a wire sculpture tells a **2-hop local blender** apart from a **global single-loop check (`ExistsHC`) or global collision check (`Element Distinctness`)** *without* just measuring shortest-path wire distance (which expander routers fool at $O(N \log N)$)?
