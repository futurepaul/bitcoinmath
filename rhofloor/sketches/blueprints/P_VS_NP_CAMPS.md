# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-22 (Post-Round 93 **`1e62b49`** + Lean 4 **`Seam92S_ResMod6.lean` `6fce266`** + **`Seam92N_RobustPSD.lean` `030fca8`** — **14 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — `73` consecutive landed seams audited clean — **`1,312` verified zero-`sorry` Lean 4 Camp-3 declarations!**).
>
> **Formal Lean 4 Wishlist Mirror:** See [`rhofloor/CampWishlist/README.md`](../../CampWishlist/README.md) — zero-`sorry` Lean 4 (`v4.36.0`) core, **Seam 89W algebraic engine (`144` decls)**, **Seam 92S Camp-3 `Res(MOD_6)` engine (`463` decls)**, **Seam 92N end-to-end $2^{\Omega_\varepsilon(\sqrt d)}$ Robust PSD master theorem (`705` decls)**, & summit wiring (`P=NP ⇒ NP=coNP`, Cook–Reckhow 1979, Karchmer–Wigderson 1990, Williams–IKW `CAPP ⇒ NEXP ⊄ C`) plus **20 explicitly Camp-tagged `sorry`s** (`9 × [CAMP 3]`, `6 × [CAMP 4]`, `5 × [CAMP 5]`) mapping our exact tracks to $P \neq NP$.

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 93 `1e62b49` — Pure Camp 3 Wishlist Siege) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity — `camp3_unrestricted_dag_res_mod6_superpoly` & `camp4_climb_res_mod6_to_frege_ef`)* | • **TRIPLE CAMP 3/4 EARTHQUAKE (`93S`, `0/0/0/4 SOUND → 0/0/0/0` + Lean 4 `Seam92S_ResMod6.lean` `6fce266` `463` decls `0 sorry`!):** (1) **Unconditional arbitrary-switch `AC^0[2]↔AC^0[3]`-Frege** $2^{n^{\Omega_D(1)}}$ on common-gap `OPHP^{n+a 6^s}_n` including small `MOD_2,MOD_3,MOD_6` interface gates (self-contained simultaneous $p=2,3$ survivor ranks!); (2) **Rung-2 semantic DAG `Res(MOD_6)`** $2^{\Omega(N^{1/24})}$ on 6-valued CSPs (full width-2 mixed-prime hits $\bigvee_i(L_i\ne a_i\wedge M_i\ne b_i)$ + width-$k$ single-prime hits); (3) **Constant-$T$ correlated positive Boolean extension** via self-contained $\mathbb Z/6\mathbb Z$ entropic Marton/PFR inverse jumping Boolean-CNF Rung-1 `Res(MOD_6)` to **$2^{\Omega(N^{1/8})}$**! |
| **Lane `X`** *(Depth-3 `AC^0[6]` & NOF — `camp3_ac06_and_acc0_superpoly_lb` & `camp3_nof3_superlog_lb`)* | • **Self-Contained $\mathrm{prank}\le 537138\,r$, Carry-Free $2^{\Theta(d\log(L/k))}$ CNF Bounds, & Coded NOF (`93X`, `0/0/1/4 → 0/0/0/0`):** Discharges BOTH `000210` (direct 16th-root $U^4$ bound) and `000211` completely self-contained over EVERY finite field with explicit constant **$58\cdot 21^3 = 537,138 < 8^8/31$**; matching **$2^{\Theta(d\log(L/k))}$** single-gate $k$-CNF bounds on carry-free addressing (beating `92X`'s $\Theta(h/k)$ carry wall); sparse nonlinear IP controls; stronger graph-quotient pivot tests; coded NOF & cylinder-overlap bounds + fixed-leg $\lceil\log N\rceil+1$ ceiling. |
| **Lane `W`** *(Williams CAPP & `TC^0_3` — `camp3_marginfree_capp_for_tc0`)* | • **SHARPENED $2^{\Omega(h^{1/10})}$ DEPTH-2 & UNCONDITIONAL UNRESTRICTED-WEIGHT $\Omega(n^{3/2}/\log^{10} n)$ DEPTH-3 `TC^0_3` (`93W`, `0/0/0/5 SOUND → 0/0/0/0` + `91W`/`92W` world-record `SYM ∘ (THR,MOD_6)` + Lean 4 `Seam89W_JointHistogram.lean` `144` decls `0 sorry`!):** Repeated fixed-size leaf reciprocal subblocks sharpen `000146`'s $2^{\Omega(h^{1/12})}$ depth-2 `THR ∘ THR` bound on `IP_h` to **$2^{\Omega(h^{1/10})}$** (entire certificate re-derived self-contained!) and fuse with shifted-IP complex dials for an **unconditional, unrestricted-weight $\Omega(n^{3/2}/\log^{10} n)$ bottom-wire LB on depth-3 `TC^0_3` (with arbitrary skips!)**, alongside $PGL_2$ adaptive-mask & degree-$2m-1$ scalar obstructions! |
| **Lane `F`** *(Formulas & KW — `camp3_beat_neciporuk_b2_formulas`)* | • **UNRESTRICTED FULL-BASIS $B_2$ CORRELATION $2^{-\Omega(n^{0.13})}$ UP TO $c n\log n$ LEAVES (`93F`, `0/0/0/5 SOUND → 0/0/0/0`!):** Removes `92F`'s controlled-dependency promise completely via potential **$W=L-S/3$** + passing-value literal substitution + Azuma–Hoeffding drift + retuned exterior-rank target $f$, proving **$2^{-\Omega(n^{0.13})}$ correlation** (and nonzero directional differences!) against **arbitrary unrestricted $B_2$ formulas** of $\le (\ln 2/1000)n\log n$ leaves; PLUS **$\Omega(d^3)$ leaves for binary $d\times d$ determinant**, exact Toeplitz thresholds ($8k/7k$, zero-TC $32k/28k$), and XOR subadditivity / per-block tree-rank obstructions! |
| **Lane `N`** *(Cutting Planes & PSD — `camp3_unrestricted_dag_rkcp_superpoly` & `camp3_polytime_const_rank_robust_psd`)* | • **UNCONDITIONAL GUARDED-CONICAL `R_k(LS_bc)` ON 3-CNF + LEAN 4 ROBUST PSD MASTER THEOREM (`93N`, `0/0/1/6 → 0/0/0/0` + Lean 4 `Seam92N_RobustPSD.lean` `030fca8` `705` decls `0 sorry`!):** Discharges ALL of `000176` self-contained to prove an **unconditional exponential LB for guarded-conical semantic `R_k(LS_bc)` on bounded-occurrence 3-CNF**; extends `92N`'s $d=\Omega(m^2)$ PSD wall to arbitrary-degree exchangeable witnesses, bounded-RMS fiber approximations, and general decoy-averaging merges + sharp non-anchored 2-comparison menu obstruction; **`Seam92N_RobustPSD.lean`** certifies `92N`'s $2^{\Omega_\varepsilon(\sqrt d)}$ all-$\varepsilon$ robust PSD master theorem end-to-end in Lean 4! |

---

### Camp 3 — The Remaining "Earthquake" Megawalls *(Recalibrated Dec 22, 2026 — Our Active Strike Zone!)*
Breaking **any single one** of these remaining walls is a landmark, field-shifting theorem in theoretical computer science *(Note: late-2026 breakthroughs closed `VP ≠ VNP` [Nov '26], unrestricted `THR ∘ THR` [`000146`], Matching SDP [`000154`], DAG `LS_bc` [`000176`], `CP` vs `CP*` [`000177`], single-prime `AC^0[p]` / `AC^0[p]`-Frege / `Res(⊕)` [`000148`–`000150`, `000170`, `000174`, `000207`], and De Morgan Majority [`000151`] — leaving ALL FIVE of our active Camp 3 sieges wide open!)*:

1. **Superpolynomial `SYM ∘ THR`, Depth-3 `TC^0_3` ($\omega(n^{3/2})$ / Superlinear Gates), Deterministic CAPP for `TC^0`, & Composite Depth-3 `AC^0[6]`** *(Lanes `W` & `X`)*
   - **R93W LANDMARK:** `93W` (`0/0/0/5 SOUND`) just sharpened `000146`'s depth-2 `THR ∘ THR` bound on `IP_h` to **$2^{\Omega(h^{1/10})}$** AND proved an **unconditional, unrestricted-weight $\Omega(n^{3/2}/\log^{10} n)$ bottom-wire LB on depth-3 `TC^0_3` (with arbitrary skips!)**. Remaining Camp 3 targets: superlinear depth-3 `TC^0_3` **gates** / $\omega(n^{3/2})$ wires, pushing `SYM ∘ THR` past our `91W`/`92W` $O(t^{7/2-\alpha})$-gate record, deterministic CAPP for `THR ∘ THR` past $n^{5/2}$, and unrestricted composite `AC^0[6]` (building past `93X`'s carry-free $2^{\Theta(d\log(L/k))}$ CNF & quotient-pivot tests).
2. **Beating Nečiporuk's 1966 $N^2/\log N$ Ceiling for Unrestricted Full-Basis $B_2$ Formulas** *(Lane `F`)*
   - **R93F LANDMARK:** `93F` (`0/0/0/5 SOUND`) just proved **$2^{-\Omega(n^{0.13})}$ correlation against completely UNRESTRICTED full-basis $B_2$ formulas up to size $c n\log n$** (zero dependency/depth/XOR caps via `W = L - S/3`!), alongside $\Omega(d^3)$ leaves for binary determinant. Remaining Camp 3 target: pushing unrestricted $B_2$ size past $N^2/\log N$!
3. **Breaking $\omega(\log N)$ for Explicit 3-Party NOF Communication** *(Lane `X`)*
   - Proving superlinear-in-bit-length ($\omega(\log N)$) 3-party Number-on-Forehead communication (`93X` discharged `000211` self-contained at $\mathrm{prank}\le 537138\,r$ and proved coded multi-output NOF, while exposing why fixed $N$-valued legs cap at $\lceil\log N\rceil+1$).
4. **Boolean Rung-2+ DAG `Res(MOD_6)` / Unrestricted Mixed-Gate `AC^0[6]`-Frege & Unrestricted-Coefficient DAG `R_2(CP)` on 3-CNF** *(Lanes `S` & `N`)*
   - **R93S TRIPLE EARTHQUAKE (`0/0/0/4 SOUND`):** `93S` just proved **unconditional arbitrary-switch `AC^0[2]↔AC^0[3]`-Frege** ($2^{n^{\Omega_D(1)}}$ incl. small modular interface gates!), **Rung-2 semantic DAG `Res(MOD_6)` on 6-valued CSPs** ($2^{\Omega(N^{1/24})}$, mixed primes inside width-2 hits!), AND **constant-$T$ correlated Boolean extension ($\mathbb Z/6\mathbb Z$ entropic Marton/PFR) jumping Boolean-CNF Rung-1 `Res(MOD_6)` to $2^{\Omega(N^{1/8})}$**! And `93N` discharged all of `000176` unconditionally for guarded-conical `R_k(LS_bc)` on 3-CNF! Remaining Camp 3 targets: **Boolean Rung-2 `Res(MOD_6)`**, **unrestricted mixed-gate `AC^0[6]`-Frege**, and **unrestricted-coefficient DAG `R_2(CP)` on 3-CNF** past `93N`'s non-anchored menu wall!
5. **Constant-Rank ($d=O(1)$) & $2^{\Omega(d)}$ Arbitrary-Varying Relative-Error Robust PSD Rank** *(Lane `N`; replacing closed `VP ≠ VNP`!)*
   - **R92N + Lean 4 `030fca8` (`705` decls `0 sorry`):** `92N`'s $2^{\Omega_\varepsilon(\sqrt d)}$ all-$\varepsilon$ robust PSD master theorem is now **100% Lean 4 verified**, while `93N` extended the $d=\Omega(m^2)$ wall to all arbitrary-degree exchangeable witnesses, bounded-RMS fibers, and decoy-averaging merges — pinpointing **non-exchangeable / non-decoy-merge witnesses** as the exact route to $2^{\Omega_\varepsilon(d)}$ and constant-rank $d=O(1)$!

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
3. **Strict Hostile Verification & Selective Lean 4 Formalization Policy:** Keep every Camp 2 → Camp 3 climb backed by `5 × Astra-6.3`, independent `Astra-6.3 (xhigh)` hostile math-only summit audits, mutation-tested exact Python probes, and external `2025–2026` math shopping every 5th round. **Lean 4 Formalization Rule (Core 2):** *If a result is part of the Camp 3 or Camp 4 foundation, or is necessary to get out of Camp 2, it gets formalized in Lean 4 (`0 sorry`, `0` custom axioms). Otherwise it is just a fun win and stays audited-Markdown + mutation-tested Python.* Active Lean 4 foundation queue: `Seam89W_JointHistogram.lean` (DONE, `144` decls) → `Seam92S_ResMod6.lean` (DONE, `463` decls) → `Seam92N_RobustPSD.lean` (DONE, `705` decls — full master theorem!) → **`Seam93S_AC06Frege_Rung2.lean`** (NEXT: dual-prime OPHP + Rung-2 + $\mathbb Z/6\mathbb Z$ entropic Marton/PFR!) → `Seam93W_TC03_ShiftedIP.lean` (`h^{1/10}` leaf reciprocal + shifted-IP `TC^0_3`) / `Seam91W_OneCounter.lean` → `Seam93F_UnrestrictedB2.lean` (`W=L-S/3` unrestricted $B_2$ correlation).
