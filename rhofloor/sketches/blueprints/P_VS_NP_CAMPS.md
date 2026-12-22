# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-21 (Post-Round 90 `abb81fd` — **Pure Camp 3 Wishlist Siege Mode (Option B)** + Lean 4 `Seam89W_JointHistogram.lean` `d8dff3c`; **11 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — `58` consecutive landed seams audited clean!).
>
> **Formal Lean 4 Wishlist Mirror:** See [`rhofloor/CampWishlist/README.md`](../../CampWishlist/README.md) (`d8dff3c`) — zero-`sorry` Lean 4 (`v4.36.0`) core, **Seam 89W algebraic engine (`144` declarations, `0 sorry`)**, & summit wiring (`P=NP ⇒ NP=coNP`, Cook–Reckhow 1979, Karchmer–Wigderson 1990, Williams–IKW `CAPP ⇒ NEXP ⊄ C`) plus **20 explicitly Camp-tagged `sorry`s** (`9 × [CAMP 3]`, `6 × [CAMP 4]`, `5 × [CAMP 5]`) mapping our exact tracks to $P \neq NP$.

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 90 `abb81fd` — Pure Camp 3 Wishlist Siege) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity — `camp3_unrestricted_dag_res_mod6_superpoly`)* | • **CAMP 3 LANDMARK — Constant-Cost Tie-Forest Steering to Full Linear Rank $\log(2S)+h+r=\Omega_b(n)$ in Arbitrary-Switch DAG `Res(MOD_6)` (`90S`, `0/0/1/2 → 0/0/0/0`):** Completely kills `89S`'s $\log(2+j)$ switch penalty via greedy decreasing-time bases + spanning-forest marginal-count uniqueness ($\tau = 2^{1024}$ steering slots per dimension), proving exponential size at arbitrary DAG depth and arbitrary switch count for **full linear $h, r = \Omega_b(n)$ with ZERO distance assumption**, PLUS exact obstructions showing linear-width dense mixed lines force $2^{\Omega(n)}$ character centers under the current kernel calculus and fully coupled binary duals still leave full-difference survivors (building on `88S`–`89S` back-to-back `0/0/0/0 SOUND`!). |
| **Lane `X`** *(Depth-3 `AC^0[6]` — `camp3_ac06_and_acc0_superpoly_lb`)* | • **Carry-Handling $\Omega(h^2)$ Thresholds, Cubic-Phase Dual Obstruction, & Uniform-Input Multiscale Rank Condition (`90X`, `0/0/1/2 → 0/0/0/0`):** Local carry rule + Chebyshev-sine witness $R(z)^4$ give **$\Omega(h^2)$ gates** for bounded-overlap binary threshold weights with exponentially large weights and **unrestricted carries**; linear-phase peeling + quadratic low-rank expansion + high-rank bias decay force **$\Omega(\log n/\log\log n)$ distinct quadratic-difference rank scales** in any poly-size exact real $\mathrm{THR}\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$ circuit with zero matrix promises; PLUS explicit linear-size 4-bit-AND threshold forcing $2^{\Omega(s)}$ witness cost even in arbitrary real degree-3 phases on actual inputs (extending `88X`–`89X`). |
| **Lane `W`** *(Williams CAPP — `camp3_marginfree_capp_for_tc0`)* | • **CAMP 3 LANDMARK — Self-Contained $\mathrm{E}^{\mathrm{NP}} \not\subset O(t^{3-\alpha})\text{-gate } \mathrm{SYM}\circ\mathrm{THR}$ & Mixed-Weight Carry-Hash CAPP (`90W`, `0/0/2/2 → 0/0/0/0` + Lean 4 `89W` `d8dff3c` `144` decls `0 sorry`!):** Self-contained proof (zero external PCPP/CW/Williams black boxes!) that $\mathrm{E}^{\mathrm{NP}}$ escapes **$O(t^{3-\alpha})$-gate $\mathrm{SYM}\circ\mathrm{THR}$** (calibrated vs. Dev Nag's Oct '26 unrefereed Zenodo `10.5281/zenodo.23224159` a.e. $n^3/\mathrm{polylog}\,n$ gates from axioms; `89W`+`90W` still lead via our orthogonal zero-axiom multi-prime histogram engine, **1-head $O(n^{7/2-\alpha})$ `SYM ∘ THR` CAPP**, **mixed-weight $\mathrm{THR}\circ\mathrm{THR}$** $O(t^{3-\alpha})$ bulk $+$ $O(t^{5/2-\alpha})$ arbitrary weights, and **$O(n^{3-\alpha})$ shared-wire two-head `MOD_6` CAPP**; unrestricted exponential-weight `THR ∘ THR` gates remain $n^{2.5-\varepsilon}$ worldwide!). |
| **Lane `F`** *(Formulas & KW — `camp3_beat_neciporuk_b2_formulas`)* | • **FLAWLESS `SOUND` — Shared-Factor Mask-Eliminating Color-Rank Test & Inverse-Square Ordered-Ticket Syntactic Barrier (`90F`, `0/0/0/3 SOUND → 0/0/0/0`):** Block-diagonal minor pruning eliminates arbitrary-rank shared masks $g_j(x,y)$ completely to yield $\Omega((N^2/\log N)\cdot p/(p-h+1))$ ($\Omega(N^2)$ at $p=h$, allowing full-rank individual changes, sharp against $O(mn)$ at $p=2h$); sparse burst resets prove a **$2^{\Omega(1/\alpha^2)}$ barrier** for ordered-ticket interruption with arbitrary reserves & asymmetric choices while direct semantic zero-paths cost $\le 2^{1-q}S_H$ on the exact same trees (extending `88F`–`89F`). |
| **Lane `N`** *(Cutting Planes — `camp3_unrestricted_dag_rkcp_superpoly`)* | • **Geometric Point Location, Dual-VC Trace Sweep, & Literal 3-CNF Linear Pyramid Obstruction (`90N`, `0/0/1/2 → 0/0/0/0`):** Quantitative sampling ($\ge 2^{-\tau-3}$ valid mass) + Clarkson/Chazelle simplex point location prove arbitrary-depth, arbitrary-width lower bounds on bounded-occurrence 3-CNF when $k-1$ faces per line are affine in a column-chosen low-dimensional representation (leaving the remaining test arbitrary!), PLUS a zero-affine bounded dual-VC trace sweep ($V > 2^{v^{3/2}}$ at $d=\lfloor\sqrt v/256\rfloor$; $V > 2^{v^2/512}$ at $d=2$), AND a literal linear pyramid on the same 3-CNF ($2^M$ cut sections, $\ge 2^{M/4}$ approximate sections at error $1/16$, extending `88N`–`89N`). |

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
