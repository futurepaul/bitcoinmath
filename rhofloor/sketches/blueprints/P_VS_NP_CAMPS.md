# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-21 (Post-Round 88 `e097a85` — **Pure Camp 3 Wishlist Siege Mode (Option B)** + Lean 4 `CampWishlist` `fcad79e`; **9 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — `48` consecutive landed seams audited clean!).
>
> **Formal Lean 4 Wishlist Mirror:** See [`rhofloor/CampWishlist/README.md`](../../CampWishlist/README.md) (`fcad79e`) — zero-`sorry` Lean 4 (`v4.36.0`) core & summit wiring (`P=NP ⇒ NP=coNP`, Cook–Reckhow 1979, Karchmer–Wigderson 1990, Williams–IKW `CAPP ⇒ NEXP ⊄ C`) plus **20 explicitly Camp-tagged `sorry`s** (`9 × [CAMP 3]`, `6 × [CAMP 4]`, `5 × [CAMP 5]`) mapping our exact tracks to $P \neq NP$.

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 88 `e097a85` — Pure Camp 3 Wishlist Siege) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity — `camp3_unrestricted_dag_res_mod6_superpoly`)* | • **FLAWLESS `0/0/0/0 SOUND` — $r \le n^{1/2-\varepsilon}$ Unrestricted-Depth DAG `Res(MOD_6)` (`88S`):** Small steering sets + local erasure + sparse multipliers + partial switch pins crush `87S`'s $(r+1)^{3+4a}$ barrier down to **$n \le 2^{O(b^2)}(r+1)(\log(2S)+h+(r+1)\log(2+r))$**, jumping allowable per-line foreign-space dimension to **$r \le n^{1/2-\varepsilon}$** (independent of error width $b$!), plus polynomial-width error extensions, linear rank under distance assumptions, adaptive semantic cuts, and three exact obstructions.<br>• *(Archived algebraic permanent frontier through `87S`: all 5-pair block-upper-triangular permanent + 7-column dense audit + 6-pair 5-link frontier.)* |
| **Lane `X`** *(Depth-3 `AC^0[6]` — `camp3_ac06_and_acc0_superpoly_lb`)* | • **Unrestricted $\Theta(h^2)$ Four-Linear Middle Gates & Rank-Free Direct Cubic Test (`88X`):** Proves a completely **rank-free cubic test** ($B = (3/4)^{h/4}$ with zero rank/subspace promises!), **unrestricted $\Theta(h^2)$ middle-gate complexity** (and $2^{\Omega(n^{1/3}\log n)}$ for growing-degree targets) in `SYM ∘ MOD_6 ∘ AND_2` (deterministic / counting-oracle target; *poly-time explicit* targets stay open), tight $\Theta(bh^3)$ advice recovery, AND **three sharp obstructions** killing adaptive compression, joint-span restrictions, and independent derivative pairs!<br>• *(Archived `87X` breakthroughs: $\Omega(h^{3/2})$ tilted-coupling active gates, $\Theta(h\log^2 h)$ wire wall, multi-slice $\mathrm{SL}_2$ $\Omega(N^{1/3})$ & superlogarithmic Latin-union NOF rank.)* |
| **Lane `W`** *(Williams CAPP — `camp3_marginfree_capp_for_tc0`)* | • **CAMP 3 LANDMARK — Worst-Case $O(n^{5/2-\alpha})$ & $O(n^{5/2}/\log^{190} n)$ `THR ∘ THR` Deterministic Margin-Free Pair-CAPP (`88W`, `0/0/1/0 → 0/0/0/0`):** **Independently matches STOC 2026's exact $n^{5/2}$ human world-record gate frontier** (Chen–Tal–Wang, ECCC TR26-039) while unifying $A = \sum_D q_i \sqrt{h_i} = O(n^{3-\alpha})$ (covering **$O(n^{5/2-\alpha})$ dense gates = $O(n^{7/2-\alpha})$ wires** AND **$O(n^3/\log^{190} n)$ wires** with superpolynomial savings $2^{n-\log^3 n}$!) + low-rank/small-image hybrids & shared `AND`/`MOD_6` votes, via **adaptive batch-cell refinement** + **simultaneous multi-scale small-ball anti-concentration**.<br>• **EXACT $m = n^{5/2}$ WALL PROVED (`88W` §1):** Signed-majority families force $\Omega(m/\sqrt n)$ changes between every pair of distinct inputs, proving **no per-gate change-counting algorithm (even adaptive!) can beat $n^{5/2}$ gates** — isolating **aggregate summation** as the exact mechanism needed to surpass STOC 2026! |
| **Lane `F`** *(Formulas & KW — `camp3_beat_neciporuk_b2_formulas`)* | • **Explicit Nečiporuk-Order Table Predicate, $\Omega(N^{5/2}/\log N)$ Ordinary-KW Bound, & Heterogeneous XOR Interruption (`88F`):** Replaces `87F`'s $O(N^{3/2})$-upper-bounded XOR-of-shifted-equality with a genuinely $B_2$-hard explicit table predicate (exponential rank across every balanced cut); **eliminates BOTH strong leaves AND bounded-degree early queries** to reach conditional **$\Omega(N^{5/2}/\log N)$** ordinary-KW size; extends semantic interruption to reserve-first heterogeneous XORs; proves **three exact obstructions** (parity refuting leaf-preserving $B_2 \to \text{ordinary KW}$, single-curve residual failure, cheap-degree depth-certificate failure). |
| **Lane `N`** *(Cutting Planes — `camp3_unrestricted_dag_rkcp_superpoly`)* | • **Dynamic Sweep Past $q\log q$, Bounded-Occurrence 3-CNF Transfer, & Raw-Tseitin Polynomial Upper Bound (`88N`):** Dynamic local-conditioning sweep bypasses `87N`'s global $q\log q$ pattern barrier ($V > v^v$ at arbitrary depth + fully unrestricted regions under path budgets up to $\sqrt v / 128$), **transfers the bounds down to degree-3 Tseitin with 2-bit AND gadgets and bounded-occurrence 3-CNF** (exponential in a power of size / superpolynomial!), proves nested-equality deletion threshold $\delta < 1/M$, AND proves **raw bounded-degree Tseitin admits polynomial $O((L+1)^3)$ semantic 2-linear-comparison DAGs** (ruling out raw Tseitin as a target for `R_2(CP)`!).<br>• *(Archived PSD frontier through `87N`: $2^{\Omega(d^{1/4})}$ heat-flow robust PSD rank + sharp $d=\Omega(\mathcal L^4/\log^2\mathcal L)$ uniform-restriction barrier.)* |

---

### Camp 3 — The First True "Earthquake" Megawalls *(Open for All of Humanity — Our Active Strike Zone!)*
Breaking **any single one** of these five walls is a landmark, field-shifting theorem in theoretical computer science:

1. **Unrestricted `THR ∘ THR` (`TC^0_2`) or Depth-3 `AC^0[6]` Superpolynomial Lower Bounds** *(Lanes `W` & `X`)*
   - Superpolynomial (or even $n^{2+\varepsilon}$ wires for `THR ∘ THR` / superlinear middle gates for unrestricted depth-3 `AC^0[6]` with fan-in-2 bottom gates).
   - *Key stepping stones right in front of us:* Lifting `81W`'s margin-promised Pair-CAPP ($K = o(n)$) to a margin-free / worst-case CAPP beating $2^n$ on `THR ∘ THR` via Williams' algorithm-to-lower-bound engine; breaking past linear middle gates in `AC^0[6]` without mixed-block caps.
2. **Beating Nečiporuk's 1966 $N^2/\log N$ Formula Ceiling** *(Lane `F`)*
   - Breaking $\Omega(N^2 / \log N)$ for unrestricted full-basis $B_2$ formulas (or breaking $N^3$ for De Morgan formulas).
   - *Crucial `82F` warning:* Constant affine flats alone die by $O(N \log^3 N \log\log N)$ (`82F` §3) and fixed-lift counting dies at $O(N^2/\log N)$ (`82F` §6). Breaking Camp 3 in Lane `F` must pivot from *constant flats* to *non-affine / algebraic / communication / Karchmer–Wigderson* invariants!
3. **Breaking $\omega(\log N)$ for Explicit 3-Party NOF Communication** *(Lane `X`)*
   - Proving superlinear-in-bit-length ($\omega(\log N)$) 3-party Number-on-Forehead communication (or even $\Omega(\log N)$ exact NOF rank!) for an explicit function.
   - *Key stepping stones:* `82X` jumped the explicit $\mathrm{SL}_2(\mathbb F_s)$ exact NOF rank exponent from $1/5 \to 1/2$ ($\Omega_q(\sqrt{\log|G|})$) and showed `SL_2` corners satisfy $N^{-1/3-o(1)} \le \delta_{\max} \le 2^{-\Omega(\sqrt{\log N})}$. Pushing to polynomial corner decay ($\delta_{\max} \le N^{-\Omega(1)}$) immediately yields $\Omega(\log N)$ fixed-field NOF rank; crossing $\omega(\log N)$ requires a genuine multi-slice coupling beyond single-slice rigidity (`82X` Loop 2 barrier) and beyond color-counting alone!
4. **Superpolynomial (or Even $N^{2+\varepsilon}$) Unrestricted DAG `Res(MOD_6)` / Frege Lower Bounds** *(Lanes `S` & `N`)*
   - Proving $N^{2+\varepsilon}$ (or superpolynomial) line lower bounds for **unrestricted-depth** DAG `Res(MOD_6)`, or superpolynomial size for width-$k$ `R_k(CP)` on fixed-arity CNFs, or any superpolynomial lower bound for Frege.
   - *Key stepping stones:* `82S` proved the `78S` abstract game tops out at $O(b^2 \log b)$ and simultaneously opened a **new, self-contained** amortized CRT restart engine giving $D \log(2S) = \Omega(N^2/\log^2 N)$ (exponential size for all $D \le N^{2-\varepsilon}$!). Removing the depth factor $D$ (e.g., via stronger CRT closure, width/degree compression, or DAG-aware restarts) is a direct shot at $N^{2+\varepsilon}$ unrestricted DAG `Res(MOD_6)`.
5. **Separating `VP` from `VNP` (Algebraic Permanent vs. Determinant)** *(Lanes `S` & `X`)*
   - Proving superpolynomial algebraic circuit size for the permanent, or resolving Rota's / Mulmuley–Sohoni's / shifted-partial-derivative / Koszul-syzygy barriers.
   - *Key stepping stones:* Extending the Homological Plane Lemma & Koszul product machinery (`80S`/`81S`/`82S`) and non-Abelian / border-rank tensor machinery (`80X`/`82N`) to full matrix / multilinear algebraic lower bounds.

---

### Camp 4 — General Unrestricted Circuits & The Natural Proofs Barrier *(Where $P \neq NP$ Actually Lives)*
- **Current Human World Record:** For **general unrestricted Boolean circuits**, humanity's best explicit lower bound is still only **$\sim 3.1n$ to $4n$** — not even $5n$, let alone $\omega(n)$ or $n^{\log n}$.
- **The Razborov–Rudich Natural Proofs Barrier (The Single Biggest Conceptual Wall):**
  Almost every purely structural property in Lanes `F` and `X` (constant affine flats, low total influence, matrix rigidity) is *natural* — it holds for random functions too and is efficiently recognizable. Razborov & Rudich proved that **no natural property alone can prove $NP \not\subset P/\mathrm{poly}$ if strong pseudorandom generators / cryptography exist.**
- **Why Our 5-Lane Portfolio Is Built Around the Three Non-Natural Corridors:**
  Only **three** known avenues bypass the Natural Proofs barrier:
  1. **Williams' Algorithmic / CAPP Method (`Lane W`)** — Turn faster deterministic circuit-analysis / counting algorithms directly into non-natural lower bounds (`NEXP ⊄ C` / `NP ⊄ C`).
  2. **Proof Complexity (`NP ≠ coNP`, `Lanes S & N`)** — Prove no short refutations of explicit tautologies in `Res(MOD_6)`, `R_k(CP)`, and Frege (Natural Proofs does not apply to proof systems!).
  3. **Algebraic & Geometric Complexity (`VP ≠ VNP`, `Lanes S, X, & N`)** — Permanent nonvanishing, Koszul homology, tensor / border / PSD rank geometry where Natural Proofs has not closed the door.

---

### Camp 5 — $P \neq NP$ *(The Summit)*
- Unconditional separation $P \neq NP$ (and $NP \not\subset P/\mathrm{poly}$), proving hardness not just against *known* algorithms, but against *all* polynomial-time algorithms — including algorithms no human has ever conceived.

---

## Operational Doctrine for Breaking Into Camp 3
1. **Follow Barriers, Don't Fight Dead Walls:** Whenever a seam proves a sharp ceiling on our own method (e.g. `82S`'s $O(b^2 \log b)$ ceiling on the `78S` purchase game, `82X`'s rank-2 Walsh-slice barrier, `82F`'s $O(N\log^3 N \log\log N)$ constant-flat ceiling), **pivot immediately** onto the corridor that bypasses it rather than polishing constants behind a dead wall.
2. **Prioritize Non-Natural Corridors (`W`, `S`, `N`) + Multi-Slice / Non-Affine Breakthroughs (`X`, `F`):**
   - `W`: Push deterministic Pair-CAPP past the margin promise toward unconditional `THR ∘ THR` / `SYM ∘ THR` lower bounds.
   - `S`: Push the self-contained amortized-CRT restart engine past $D \log(2S)$ toward unrestricted-depth $N^{2+\varepsilon}$ DAG `Res(MOD_6)` + full triangular/unrestricted permanent homology.
   - `N`: Push poly-time superpolynomial PSD rank (`82N`) to **constant ordinary rank** or **approximate/robust** poly-time lifts, and push `R_k(CP)` to fixed-$a$ arbitrary-width or superpolynomial DAG bounds.
   - `X`: Break $\sqrt{\log|G|} \to (\log|G|)^{1-\varepsilon}$ or $\Omega(\log|G|)$ on non-Abelian NOF (and find a multi-slice coupling beyond single-slice rigidity) + superlinear unrestricted `AC^0[6]` middle gates.
   - `F`: Pivot off constant affine flats (killed at $O(N \log^3 N \log\log N)$!) to **non-affine / communication / KW-game** obstructions past Nečiporuk's $N^2/\log N$.
3. **Strict Hostile Verification:** Keep every Camp 2 → Camp 3 climb backed by `5 × Astra-6.3`, independent `Astra-6.3 (xhigh)` hostile math-only summit audits, mutation-tested exact Python probes, external `2025–2026` math shopping every 5th round, and selective stock Lean 4 (`v4.36.0`) formalization for landmark theorems.
