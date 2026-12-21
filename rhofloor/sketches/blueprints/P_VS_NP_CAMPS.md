# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-21 (Post-Round 86 `43297b8`; **7 consecutive `5-for-5` sweeps** — `38-for-38` consecutive `0 P0 / 0 P1` independent `Astra-6.3 (xhigh)` hostile summit audits!).

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 86 `43297b8`) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity & Algebraic Permanent)* | • **Arbitrary-switch unrestricted-depth DAG `Res(MOD_6)` lower bounds (`86S`):** Coupled $\mathbb F_2[\zeta_5]/\mathbb F_3[\zeta_5]$ Polynomial Calculus quotients + random common multipliers + matroid-packed private bases prove **exponential DAG `Res(MOD_6)` bounds allowing arbitrarily many mod-2 ↔ mod-3 field switches** and shared dense background spaces ($K = r = n^{1/3}$) under bounded cross-mixing (+ exact low-degree obstruction to naive paired multipliers), building on `85S`'s $2^{O(k)}$ dyadic clock & simple-graph linear-$k$ bounds.<br>• **All 5-pair arbitrary block-upper-triangular permanent & 7-column dense audit (`86S`):** Closed **arbitrary block-upper-triangular coupling through ALL 5 sign pairs** (removing `85S`'s two-layer restriction via full internal receiver-link analysis $M, L, N$) + whole-pencil degree-$\le 2$ survival for all 7-column matrices with $\ge 4$ full-support rows or columns (254 cases) + cubic kill of all 13 lifted 5-column directions! |
| **Lane `X`** *(3-Party NOF & `AC^0[6]`)* | • **Clean $\Omega_{w,\rho}(h\log^2 h)$ wires across EVERY fixed bottom width $w \ge 1$ & $\Omega(h^{7/5})$ active gates (`86X`):** Single multi-scale Fourier + Fejér test **eliminates both $\log\log h$ losses** from `85X`; sampled mixed matrices + ternary Walsh rank push active gates to **$\Omega(h^{7/5})$** under full-rank backgrounds + sparse residuals.<br>• **Typical Latin & explicit tower-code sparse $\Omega(\log N)$ 3-party NOF rank (`86X`):** Self-contained real-stability permanent capacity + priority-reveal entropy give $O(N^{5/3})$ free selections $\implies$ **$\Omega(\log N)$ nondeterministic NOF & fixed-field exact/support rank** for typical Latin squares; self-contained characteristic-2 function-field tower code builds an **explicit sparse tensor** with $O(1)$ randomized NOF and **$\Omega(\log N)$** nondeterministic NOF & fixed-field rank; sharp private-completion core cap kills the `85X` incidence-product barrier + linear $\Omega((1-\delta)n)$ spectral slots with orthogonal slices. |
| **Lane `W`** *(Williams Algorithmic / Pair-CAPP & `THR ∘ THR`)* | • **CAMP-3 ENGINE — Shared-Star Residualization Past `85W`'s $2^p$ Wall, Sequential CRT Pair-CAPP, & Single Quasipoly-Escaping `MA` (`86W`):** Exact $\mathbb F_3$ residualization + mod-$3^{p+1}$ lifting bypass `85W`'s $2^p$ list barrier at **$O(n^{3-\alpha})$ graph wires** (even with `MOD_6`!); sequential CRT Pair-CAPP handles $o(n)$-bit parity channels at depth $d$ (+ linear-wire foreign-field rank wall); **ONE single advice-free $2^{n^{o(1)}}$-time two-sided `MA` language** beats **every fixed quasipolynomial size** $S(n) = E(2^{\lceil\log\lceil\log\log n\rceil\rceil^2})$!<br>• **Undamped `85F` branching-depth Fejér port (`86W`):** Ports `85F` branching-depth + controlled-XOR moments into certified disagreement with a pure skew-adjoint generator $G = P(iZ')P$ (no damping needed), extending `84W`'s oracle-free $\mathrm{NE}\not\subseteq A_Q$ and `85W`'s composite/triple-THR Pair-CAPP. |
| **Lane `F`** *(Formulas, Affine Flats & Influence)* | • **FLAWLESS `0/0/0/0 SOUND` (`86F`) + `85F` DOUBLE LANDMARK:** Interruptible full-basis $B_2$ affine degree-codimension reduction to **$2^{O(1/\alpha^2)}$** at codimension $\alpha S$ giving explicit **$\Omega(n\sqrt{\log n})$** on $e_d$ ($\Omega(n\log n)$ under prescribing-zero + matching scoped-game barrier); conditional **$m^2 L_0/\Lambda$** strong XOR-composition KW theorem ($\Omega(N^{9/4}/\log N)$ at $\Lambda = O(1)$); read-independent **$O(S^\beta)$** aligned-comb influence + **$\mathrm{poly}(k)$** read cost across spine modules (+ stopping-rule barrier); **$W \ge u^2 2^{\Omega(\sqrt t)}$** footprint-entropy threshold addressing (`TRY 4`, X → F) — alongside `85F`'s $k$-free branching-depth theorem and killing all fixed-degree polynomial images at $N^{1+o(1)}$. |
| **Lane `N`** *(Cutting Planes `R_k(CP)` & PSD Rank)* | • **LANDMARK `2/11 → 1/4` LEAP (`86N`, ZERO findings on PSD rank!):** Boolean heat flow $Z_t = P_t Z$ + block-tridiagonal Fourier localization + matrix heat dissipation jump poly-time robust PSD rank to **$2^{\Omega(d^{1/4})}$** ($= 2^{\Omega(\sqrt n)}$ in ambient dimension $n$, $> 3\times$ LRS'15!) across **every fixed relative error $\epsilon < 1$** (+ $n = \Omega((\log r)^2)$ method bottleneck) + bounded relative-error PSD rank for regular vanishing-direction forms (including singular non-SOS Motzkin-style forms)!<br>• **2-Comparison Selector Parity `3a + b < 63.5` (`86N`, `TRY 5: S -> N`):** Proves **$V > v^{av}$ with second-comparison range $v^{bv}$ whenever $3a + b < 63.5$** (with simplified 3-line second-moment parity sampling) + restriction-resistant opposite-comparison collision-list obstruction, extending `85N`'s $q^{7/2}$ fixed-$a=9$ jump. |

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
