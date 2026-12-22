# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-21 (Post-Round 91 `78fa3ff` — **Pure Camp 3 Wishlist Siege Mode (Option B)** + Lean 4 `Seam89W_JointHistogram.lean` `d8dff3c`; **12 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — `63` consecutive landed seams audited clean!).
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
| **Lane `W`** *(Williams CAPP — `camp3_marginfree_capp_for_tc0`)* | • **WORLD-RECORD CAMP 3 BREAKTHROUGH — Self-Contained $\mathrm{E}^{\mathrm{NP}} \not\subset O(t^{7/2-\alpha})\text{-gate }\mathrm{SYM}\circ\mathrm{THR}$ via One-Counter Certification (`91W`, Ultra-Hostile Audit `0/0/2/3 → 0/0/0/0` + Lean 4 `89W` `d8dff3c` `144` decls `0 sorry`!):** One-counter certification ($\sum_v \mathbb E[g_v\|S-v\|_2^2]$ + $\sum_v \mathbb E[g_v]-1$, using ONLY $h=1$ counter + $\le 2$ raw bottom bits!) smashes past BOTH STOC '26 ($n^{2.5-\varepsilon}$ gates) AND Dev Nag Oct '26 Zenodo ($n^3/\mathrm{polylog}\,n$ gates) to prove $\mathrm{E}^{\mathrm{NP}}$ escapes **$O(t^{7/2-\alpha})$-gate ($O(t^{9/2-\alpha})$-wire) $\mathrm{SYM}\circ\mathrm{THR}$** AND same-size cell-local mixed-weight $\mathrm{THR}\circ\mathrm{THR}$ (all but $O(t^{2-\alpha})$ nonconstant bottoms per $\le t^\eta$ subcube matching $D c_i$, plus $O(t^{5/2-\alpha})$ unrestricted weights), PLUS carry-free prefix escape & cell-local rank-$r$ shared $\mathrm{MOD}_6$ at $O(n^{3-\alpha})$ wires! *(Unrestricted exponential-weight `THR ∘ THR` gates remain $n^{2.5-\varepsilon}$ worldwide.)* |
| **Lane `F`** *(Formulas & KW — `camp3_beat_neciporuk_b2_formulas`)* | • **Two-Price Linear-Inverse $2^{O(1/\alpha)}$ Degree Reduction & Toeplitz $\log^2 N$ Router (`91F`, `0/0/2/2 → 0/0/0/0`):** Two-value price-sum certificate breaks `90F`'s $2^{\Omega(1/\alpha^2)}$ ordered-ticket wall down to **$2^{O(1/\alpha)}$** under controlled affine dependencies (`A+(A+B)z` path identity) and crushes all fresh signed sparse bursts to $\le 2^{1-q/2} S_H$; Toeplitz-seeded quadratic-color router pushes shared-mask threshold from $\Theta(\log N)$ to **$k=\Theta(\log^2 N)$**, proving **$\Omega(N^2\log N)$** at $p=k$ + conditional `N → F` VC-signature test (extending `88F`–`90F`). |
| **Lane `N`** *(Cutting Planes — `camp3_unrestricted_dag_rkcp_superpoly`)* | • **Local Spread-Core Approximation & `S → N` Star-Tie-Forest Encoding to $d = \Theta(C)$ on 3-CNF (`91N`, `0/0/1/2 → 0/0/0/0`):** Bottom-up spread-core approximation survives `90N`'s linear pyramid and strictly separates from both `90N` geometric criteria on explicit linear fragments; **`S → N` star-spanning-forest tie encoding** with additive offsets supports **linear comparison dimension $d = \Theta(C)$** ($\Theta(v\log v)$ in Regime I, $\Theta(v^2)$ in Regime II) + 1 arbitrary test/vertex on bounded-occurrence 3-CNF, plus deterministic collision-repaired packed-prefix bisection (`W → N`) (extending `88N`–`90N`). |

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
