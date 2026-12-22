# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-22 (Post-Round 92 **`bfb90db`** — **Nuclear `crypto-notes` Plug-In Double Breakthrough!** — **13 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — `68` consecutive landed seams audited clean — Pure Camp 3 Wishlist Siege Mode (Option B) + Lean 4 `Seam89W_JointHistogram.lean` `d8dff3c`!).
>
> **Formal Lean 4 Wishlist Mirror:** See [`rhofloor/CampWishlist/README.md`](../../CampWishlist/README.md) — zero-`sorry` Lean 4 (`v4.36.0`) core, **Seam 89W algebraic engine (`144` decls, `0 sorry`)**, **Seam 92S Camp-3 Boolean-CNF `Res(MOD_6)` engine (`463` decls, `0 sorry`)**, & summit wiring (`P=NP ⇒ NP=coNP`, Cook–Reckhow 1979, Karchmer–Wigderson 1990, Williams–IKW `CAPP ⇒ NEXP ⊄ C`) plus **20 explicitly Camp-tagged `sorry`s** (`9 × [CAMP 3]`, `6 × [CAMP 4]`, `5 × [CAMP 5]`) mapping our exact tracks to $P \neq NP$.

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 92 `bfb90db` — Pure Camp 3 Wishlist Siege) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity — `camp3_unrestricted_dag_res_mod6_superpoly`)* | • **CAMP 3 EARTHQUAKE BREAKTHROUGH — Unrestricted DAG Rung-1 `Res(MOD_6)` Exponential Lower Bound on Boolean CNFs (`92S`, Ultra-Hostile Audit `0/0/2/3 → 0/0/0/0`!):** Adapts `000174`'s closure game onto $\mathcal L_2\times\mathcal L_3$ + invents a **basis-averaging positive Boolean extension** on 3-bit majority fibers ($\mu=1/768$, $T=O(\log m)$), shattering ALL THREE `91S` algebraic walls to prove **$2^{\Omega((N/\log^2(2N))^{1/10})}$** lines on explicit bounded-width linear-size Boolean CNFs (unrestricted depth, arbitrary switches, **ZERO foreign-rank cap**, even bounded-fan-in semantic inference!) AND **$2^{\Omega(N^{1/10})}$** on 6-valued CSPs — PLUS syntactic $2^{O(\log^8 S)}$ interpolation (`000175`) and arbitrary-switch `AC^0[2]↔AC^0[3]`-Frege reduction on `OPHP^{n+a6^s}_n` (`000170`), alongside sharp $\Omega(\log d)$ prior-independence and Rung-2 disjointness obstructions! |
| **Lane `X`** *(Depth-3 `AC^0[6]` — `camp3_ac06_and_acc0_superpoly_lb`)* | • **Composite `AC^0[6]` Künneth IP Correlation, Positive Bergman Localization, Width-$k$ CNF Reduction, & 4-Player NOF Direct Product (`92X`, `0/0/2/5 → 0/0/0/0`):** Proves stretched-exponential **$2^{-\Omega((N/w^2)^{1/3})}$** IP correlation for restricted composite circuits with dense ternary controls (`000149`), localized **positive Bergman-kernel density** ($W=1-T\operatorname{Re}(PT)$) replacing `000207` abandonment, **clause-count-independent $2\exp(-c_1 h/k)$** correlation on $Q=16$ columns (`000150`) + quadratic ordered-comparison tradeoff $s+1=\Omega(h^2/(k^2(1+b)^2))$, sharp inverse-free $p^{R/2}$ rank-defect bound, and **4-player multi-output NOF direct product** (plus conditional `000210`/`000211` implications & 4 exact obstructions, extending `91X`). |
| **Lane `W`** *(Williams CAPP — `camp3_marginfree_capp_for_tc0`)* | • **WORLD-RECORD `SYM ∘ (THR, MOD_6)` & Shifted-IP Depth-3 `TC^0_3` Dials (`92W`, `0/0/1/4 → 0/0/0/0` + `91W` `0/0/2/3` + Lean 4 `89W` `d8dff3c` `144` decls `0 sorry`!):** Extends `91W`'s world-record $\mathrm{E}^{\mathrm{NP}} \not\subset O(t^{7/2-\alpha})$-gate `SYM ∘ THR` (one-counter certification) to unified **mixed `SYM ∘ (THR, MOD_6)`** ($\sum_{\mathrm{THR}}\sqrt{d_i}=O(n^{4-\alpha})$, $O(n^{3-\alpha})$ modular votes, plus locally sparse side counter vectors) for BOTH deterministic CAPP and self-contained $\mathrm{E}^{\mathrm{NP}}$ escape; adapts `000147` dials to **shifted cyclic IP** retaining $\Omega(n/m)$ intact pairs for an **unconditional $\Omega(n^{3/2}/\log^2 n)$ depth-3 `TC^0_3` bottom-wire LB** under poly normalized top weight (conditional $\Omega(n^{3/2}/\log^{12} n)$ without weight caps); proves sharp reciprocal capacity and **optimal real rank-$r$ Boolean decoding degree $2r+1$**! |
| **Lane `F`** *(Formulas & KW — `camp3_beat_neciporuk_b2_formulas`)* | • **Exterior-Rank $2^{-\Omega(n^{0.13})}$ Controlled-Dependency $B_2$ Correlation & Zero-TC Router Refutation (`92F`, `0/0/2/4 → 0/0/0/0`):** Ports `000198` exterior-algebra leading-form rank $\rho(P)$ to prove **$2^{-\Omega(n^{0.13})}$ correlation** (and conditional Shannon entropy bounds + semantic extension) against controlled-dependency $B_2$ formulas of size $o(n\log n)$ and directional derivatives; sharply proves the $p=32k$ Toeplitz router hits counting-order size with **zero total correlation** (killing naive `000118` gain for $p\gg k$) + hereditary-restriction and low-slack obstructions (extending `91F`'s $2^{O(1/\alpha)}$ degree reduction & $\Omega(N^2\log N)$ Toeplitz router). |
| **Lane `N`** *(Cutting Planes & PSD — `camp3_unrestricted_dag_rkcp_superpoly` & `camp3_polytime_const_rank_robust_psd`)* | • **CAMP 3 PSD LANDMARK — $2^{\Omega_\varepsilon(\sqrt d)}$ All-$\varepsilon$ Entrywise Relative-Error Robust PSD Rank & 4-CNF `CP` vs `R_k(CP*)` (`92N`, `0/0/2/3 → 0/0/0/0`!):** Shatters `87N`'s $d^{1/4}$ heat-flow barrier AND strictly beats `000154` Rem 5.12's $2^{-v/2-1}$ error cap by proving **$2^{\Omega_\varepsilon(\sqrt d)}$ entrywise relative-error robust PSD rank for EVERY fixed $0\le\varepsilon<1$** via `000154` Prop 7.1 + Frobenius square-root merge on `86N` Loop 1's witness! Simultaneously proves an **explicit 4-CNF exponential separation** between linear-size `CP` and **$2^{m^{1/10-o(1)}}$** binary semantic `R_k(CP*)` up to growing width $k=m^{1/10-\delta}$ + conditional `R_k(LS_bc)` transfer (`000176`/`000177`) & 3 sharp obstructions (extending `91N`). |

---

### Camp 3 — The Remaining "Earthquake" Megawalls *(Recalibrated Dec 22, 2026 — Our Active Strike Zone!)*
Breaking **any single one** of these remaining walls is a landmark, field-shifting theorem in theoretical computer science *(Note: late-2026 breakthroughs closed `VP ≠ VNP` [Nov '26], unrestricted `THR ∘ THR` [`000146`], Matching SDP [`000154`], DAG `LS_bc` [`000176`], `CP` vs `CP*` [`000177`], single-prime `AC^0[p]` / `AC^0[p]`-Frege / `Res(⊕)` [`000148`–`000150`, `000170`, `000174`, `000207`], and De Morgan Majority [`000151`] — leaving ALL FIVE of our active Camp 3 sieges wide open!)*:

1. **Superpolynomial `SYM ∘ THR`, Depth-3 `TC^0_3`, Deterministic CAPP for `TC^0`, & Composite Depth-3 `AC^0[6]`** *(Lanes `W` & `X`)*
   - Pushing `SYM ∘ THR` past our `91W` $O(t^{7/2-\alpha})$-gate world record, breaking depth-3 `TC^0_3`, proving deterministic sub-$2^n$ margin-free CAPP for `THR ∘ THR`/`SYM ∘ THR`/`TC^0`, and proving superlinear middle gates / superpolynomial size for composite-modulus `AC^0[6]` (where all five single-prime `AC^0[p]` proofs stop dead!).
   - *Post-drop accelerators:* `000147`'s $\Omega(n/m)$ complex-dial subcube engine + `000146`'s $t\times t$ block-reciprocal weight eliminator (`Lane W`); `000149`/`000207` Künneth/Bergman + `000150` factor-2 width reduction + `000210`/`000211` $U^4$/4-tensor rank (`Lane X`).
2. **Beating Nečiporuk's 1966 $N^2/\log N$ Ceiling for Unrestricted Full-Basis $B_2$ Formulas** *(Lane `F`)*
   - Breaking $\Omega(N^2 / \log N)$ for unrestricted full-basis $B_2$ formulas (`000151` is De Morgan only; `000155` caps at $O(n^{3/2}/\sqrt{\log n})$ for acyclic NBPs).
   - *Post-drop warning & accelerators:* `000152` kills tight KRW (including $B_2$ & strong-KW at $c<1/2$ via Appendix B!) — pivot KW strictly to fixed inner functions (`XOR`) or $O(\log^2)$ loss; deploy `000198`'s exterior-algebra rank $\rho(P)$ ($2^{-\Omega(n^{0.13})}$ correlation past Gowers/Cauchy–Schwarz!), `000118`'s non-Shannon total-correlation boosting onto our Toeplitz router, and `000151`'s multi-scale slack banding.
3. **Breaking $\omega(\log N)$ for Explicit 3-Party NOF Communication** *(Lane `X`)*
   - Proving superlinear-in-bit-length ($\omega(\log N)$) 3-party Number-on-Forehead communication (untouched by `000161` and `000211`).
4. **Full Rung-2+ DAG `Res(MOD_6)` / `AC^0[6]`-Frege & Unrestricted-Coefficient DAG `R_2(CP)` on 3-CNF** *(Lanes `S` & `N`)*
   - **R92S EARTHQUAKE:** `92S` just **cracked unrestricted-depth, arbitrary-switch, zero-foreign-rank-cap DAG Rung-1 `Res(MOD_6)` on Boolean CNFs** at $2^{\Omega((N/\log^2 N)^{1/10})}$ (and $2^{\Omega(N^{1/10})}$ on 6-valued CSPs)! The active Camp 3 siege now pushes to **Rung-2 / general-clause `Res(MOD_6)`** (conjunctions inside hits), **unconditional `AC^0[6]`-Frege** (discharging `92S` §6's `000170` survivor rank ratio), and **unrestricted-coefficient DAG `R_2(CP)` on 3-CNF** (building past `92N`'s 4-CNF `CP` vs `R_k(CP*)` separation & Pareto-antichain obstruction)!
5. **Constant-Rank ($d=O(1)$) & $2^{\Omega(d)}$ Arbitrary-Varying Relative-Error Robust PSD Rank** *(Lane `N`; replacing closed `VP ≠ VNP`!)*
   - **R92N LANDMARK:** `92N` just shattered `87N`'s $d^{1/4}$ barrier to prove **$2^{\Omega_\varepsilon(\sqrt d)}$ all-$\varepsilon$ entrywise relative-error robust PSD rank** for every fixed $0\le\varepsilon<1$ (strictly beating `000154` Rem 5.12's $2^{-v/2-1}$ limit)! The remaining Camp 3 climb is pushing from $2^{\Omega_\varepsilon(\sqrt d)} \to 2^{\Omega_\varepsilon(d)}$ (breaking `92N` §3's $d=\Omega(m^2)$ quadratic-midpoint wall!) and achieving **constant ordinary rank $d=O(1)$** robust PSD lower bounds!

---

### Camp 4 — General Unrestricted Circuits ($\omega(n\log n)$ / $n^{1+\varepsilon}$) & The Natural Proofs Barrier *(Where $P \neq NP$ Actually Lives)*
- **Current Human/AI World Record (Recalibrated Dec 22, 2026):** Elementary average-case $B_2$ circuits reached **$5.23n$** (`000143`); **superlinear $> n(\log n)^c$ general $B_2$ AND quantum circuits for `P`** were proved in `000139` (and $\ge n(\log n)^c$ arbitrary-gate wires in `000145`), genuinely bypassing Relativization, Algebrization, and Natural Proofs! Because `000139`'s sorting problem sits in $O(n\log n)$, the live Camp 4 wall is now **$\omega(n\log n)$ / $n^{1+\varepsilon}$ general circuits for `P`/`NP`** (and superpolynomial `Frege` / `EF` / `IPS` proofs).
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
3. **Strict Hostile Verification & Selective Lean 4 Formalization Policy:** Keep every Camp 2 → Camp 3 climb backed by `5 × Astra-6.3`, independent `Astra-6.3 (xhigh)` hostile math-only summit audits, mutation-tested exact Python probes, and external `2025–2026` math shopping every 5th round. **Lean 4 Formalization Rule (Core 2):** *If a result is part of the Camp 3 or Camp 4 foundation, or is necessary to get out of Camp 2, it gets formalized in Lean 4 (`0 sorry`, `0` custom axioms). Otherwise it is just a fun win and stays audited-Markdown + mutation-tested Python.* Active Lean 4 foundation queue: `Seam89W_JointHistogram.lean` (DONE, `144` decls) → `Seam92S_ResMod6.lean` (DONE, `463` decls) → `Seam92N_RobustPSD.lean` ($2^{\Omega_\varepsilon(\sqrt d)}$ all-$\varepsilon$ robust PSD lift, IN PROGRESS on Core 2) → `Seam91W_OneCounter.lean` (one-counter `SYM ∘ THR` certification).
