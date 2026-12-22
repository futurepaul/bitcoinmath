# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-22 (Post-Round 91 `78fa3ff` + **Dec 22, 2026 `crypto-notes` Literature Recalibration** [`SHOPPING_SCOUT_CRYPTO_NOTES_R91.md`](SHOPPING_SCOUT_CRYPTO_NOTES_R91.md) — **Pure Camp 3 Wishlist Siege Mode (Option B)** + Lean 4 `Seam89W_JointHistogram.lean` `d8dff3c`; **12 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — `63` consecutive landed seams audited clean!).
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

| Lane | Audited Frontier Milestones (Through Round 91 `78fa3ff` — Pure Camp 3 Wishlist Siege) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity — `camp3_unrestricted_dag_res_mod6_superpoly`)* | • **CAMP 3 LANDMARK — Projected-Witness `Res(MOD_6)` Handling Linear-Rank Dense Mixed Lines & `q^{\ell-t}` Locator Wall (`91S`, `0/0/2/1 → 0/0/0/0`):** Proves **$C^a(\log R + j + v) = \Omega(n)$** independent of DAG depth, reconvergence, and switch count while permitting **full linear foreign rank in both colors** via local group elimination and char-3 truncation; simultaneously proves the **Locator Lemma** ($|\mathrm{centers}(P)|\ge q^{\ell-t}$), an alternating-guard forced-marks wall collapsing `N → S` directed obligations back to individual hits, and a $2^{k-2t}$ rank obstruction on separated / $\mathbb Z_6$ modules (extending `90S`'s constant-cost tie-forest $\log(2S)+h+r=\Omega_b(n)$!). |
| **Lane `X`** *(Depth-3 `AC^0[6]` — `camp3_ac06_and_acc0_superpoly_lb`)* | • **Exact Log-Free Weighted Star-Walk $\ell_2$ Filter & Single-Pivot Multiscale `AC^0[6]` (`91X`, `0/0/3/2 → 0/0/0/0`):** Fejér–Chebyshev weighted star-walk escape achieves exact **$h = O(\sqrt{\sum_j k_j^2})$** (zero log factor!) and **$h^2 = O(1+\sum_l d_l^2\log(2+d_l))$** for arbitrarily spaced binary columns; decreasing-radius isolation finds **one common pivot** witnessing all required multiscale rank scales in exact real $\mathrm{THR}\circ\mathrm{MOD}_6\circ\mathrm{AND}_2$; PLUS adaptive-regularity ($2^{\Theta(s)}$), 4-party quadratic-star tensor-price, and nearest-center tie obstructions (extending `88X`–`90X`). |
| **Lane `W`** *(Williams CAPP — `camp3_marginfree_capp_for_tc0`)* | • **WORLD-RECORD CAMP 3 BREAKTHROUGH — Self-Contained $\mathrm{E}^{\mathrm{NP}} \not\subset O(t^{7/2-\alpha})\text{-gate }\mathrm{SYM}\circ\mathrm{THR}$ via One-Counter Certification (`91W`, Ultra-Hostile Audit `0/0/2/3 → 0/0/0/0` + Lean 4 `89W` `d8dff3c` `144` decls `0 sorry`!):** One-counter certification ($\sum_v \mathbb E[g_v\|S-v\|_2^2]$ + $\sum_v \mathbb E[g_v]-1$, using ONLY $h=1$ counter + $\le 2$ raw bottom bits!) smashes past BOTH STOC '26 ($n^{2.5-\varepsilon}$ gates) AND Dev Nag Oct '26 Zenodo ($n^3/\mathrm{polylog}\,n$ gates) to prove $\mathrm{E}^{\mathrm{NP}}$ escapes **$O(t^{7/2-\alpha})$-gate ($O(t^{9/2-\alpha})$-wire) $\mathrm{SYM}\circ\mathrm{THR}$**, PLUS carry-free prefix escape & cell-local rank-$r$ shared $\mathrm{MOD}_6$ at $O(n^{3-\alpha})$ wires! *(Dec 22, 2026 calibration: `crypto-notes/000146` shattered unrestricted real-weight `THR ∘ THR` at $2^{\Omega(n^{1/12})}$ via $\mathrm{IP}_n$, eclipsing polynomial `THR ∘ THR` LBs — yet `000146` CANNOT touch `SYM ∘ THR`, `TC^0_3`, or deterministic CAPP since $\mathrm{IP}_n$ has size-$n$ `SYM ∘ THR` and $O(n)$ `TC^0_3`!)* |
| **Lane `F`** *(Formulas & KW — `camp3_beat_neciporuk_b2_formulas`)* | • **Two-Price Linear-Inverse $2^{O(1/\alpha)}$ Degree Reduction & Toeplitz $\log^2 N$ Router (`91F`, `0/0/2/2 → 0/0/0/0`):** Two-value price-sum certificate breaks `90F`'s $2^{\Omega(1/\alpha^2)}$ ordered-ticket wall down to **$2^{O(1/\alpha)}$** under controlled affine dependencies (`A+(A+B)z` path identity) and crushes all fresh signed sparse bursts to $\le 2^{1-q/2} S_H$; Toeplitz-seeded quadratic-color router pushes shared-mask threshold from $\Theta(\log N)$ to **$k=\Theta(\log^2 N)$**, proving **$\Omega(N^2\log N)$** at $p=k$ + conditional `N → F` VC-signature test (extending `88F`–`90F`). |
| **Lane `N`** *(Cutting Planes — `camp3_unrestricted_dag_rkcp_superpoly`)* | • **Local Spread-Core Approximation & `S → N` Star-Tie-Forest Encoding to $d = \Theta(C)$ on 3-CNF (`91N`, `0/0/1/2 → 0/0/0/0`):** Bottom-up spread-core approximation survives `90N`'s linear pyramid and strictly separates from both `90N` geometric criteria on explicit linear fragments; **`S → N` star-spanning-forest tie encoding** with additive offsets supports **linear comparison dimension $d = \Theta(C)$** ($\Theta(v\log v)$ in Regime I, $\Theta(v^2)$ in Regime II) + 1 arbitrary test/vertex on bounded-occurrence 3-CNF, plus deterministic collision-repaired packed-prefix bisection (`W → N`) (extending `88N`–`90N`). |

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
4. **Unrestricted-Depth DAG `Res(MOD_6)` / `AC^0[6]`-Frege & Unrestricted-Coefficient DAG `R_2(CP)` on 3-CNF** *(Lanes `S` & `N`)*
   - Proving superpolynomial (or $N^{2+\varepsilon}$) lower bounds for unrestricted-depth DAG `Res(MOD_6)` / `AC^0[6]`-Frege (explicitly left open by `000170` & `000174`) or unrestricted-coefficient DAG `R_2(CP)` on 3-CNF (explicitly left open by `000176` & `000177`) or superpolynomial Frege / EF lines.
   - *Post-drop accelerators:* `000174`'s modular-lattice closure game ported verbatim to $\mathcal L_2\times\mathcal L_3$ (literally matching `90S` §2 steering and bypassing all three `91S` algebraic walls for Rung-1 `Res(MOD_6)`!) + `000170` dual-prime `OPHP^{n+6^s}_n` (`Lane S`); `000176`'s Three-Lines + Matrix Scaling + Selector-Last Projection onto `91N` (`R_k(LS_bc)` + 2D Pareto scaling) + `000177` `CP` vs `R_k(CP*)` (`Lane N`).
5. **Constant-Rank & Arbitrary-Varying Relative-Error Robust PSD Rank (`2^{\Omega(\sqrt d)} \to 2^{\Omega(d)}`)** *(Lane `N`; replacing closed `VP ≠ VNP`!)*
   - `VP ≠ VNP` fell in Nov 2026 (`Hexagon 2611.00954` + `openai/math`) and Matching SDP fell in `000154` (ordinary rank $d=\Theta(n)$, uniform shift $+\varepsilon$), yet **constant ordinary rank $d=O(1)$** AND **arbitrary-varying entrywise relative-error $\varepsilon \in (0,1)$ robust PSD rank at $2^{\Omega(d)}$** remain open! Plugging `000154` Prop 7.1 onto `86N` Loop 1's $\mathbb E|D|\le 5$ witness immediately leaps past `87N`'s $d^{1/4}$ barrier to $2^{\Omega_\varepsilon(\sqrt d)}$!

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
3. **Strict Hostile Verification:** Keep every Camp 2 → Camp 3 climb backed by `5 × Astra-6.3`, independent `Astra-6.3 (xhigh)` hostile math-only summit audits, mutation-tested exact Python probes, external `2025–2026` math shopping every 5th round, and selective stock Lean 4 (`v4.36.0`) formalization for landmark theorems.
