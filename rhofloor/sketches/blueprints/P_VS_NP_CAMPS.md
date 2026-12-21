# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-20 (Post-Round 84 `9d056e2`; **5 consecutive `5-for-5` sweeps** — `28-for-28` consecutive `0 P0 / 0 P1` independent `Astra-6.3 (xhigh)` hostile summit audits!).

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 84 `9d056e2`) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity & Algebraic Permanent)* | • **Unrestricted-depth exponential `Res(MOD_6)` DAG lower bounds:** Crushed $2^{Ck^2} \to \text{linear } k$ on bundled formulas giving **$k(qr+\log(2S)) = \Omega(N)$** (allowing $k = \Theta(\log N)$ tails with $S = 2^{\Omega(N/\log N)}$ at unrestricted depth!), plus longest-unrestricted-stretch tradeoff $(1+L)\log(2S) = \Omega(b^2)$ on the original graph (`84S`, `0/0/0/1 → 0/0/0/0`), building on `83S`'s $2^{Ck^2}(qr+\log(2S)) \ge B$ and `82S`'s self-contained $D\log(2S) = \Omega(N^2/\log^2 N)$.<br>• **All-$d$ 3-base $\mathbb F_3$ permanent closure through 6 unrestricted final columns:** Projected-gradient **Plane Insertion Lemma** inserts arbitrarily many leading planes & disjoint 2-pair modules with arbitrary shifts into any linear-completion suffix; dimension-free $\mathbb F_3$ quadratic-pencil identity $r(H)+r(K)+r(H+K)+r(H-K)=3r([H\ K])$ + exhaustive 47,964-candidate check closes every invertible $6 \times 6$ block ($\deg \le 3$) and **6 unrestricted final columns across all dimensions** (`84S`), extending `83S`'s 4-pair arbitrary upper-triangular coupling. |
| **Lane `X`** *(3-Party NOF & `AC^0[6]`)* | • **$\Omega_\rho(h\log h\log\log h)$ incoming middle-layer wires** at arbitrary fixed correlation $\rho > 0$ for the quadratic-bottom mod-3/mod-6 model (breaking `83X`'s $h\log h$ via short-relation packing + coset rank!) + joint ternary rank $\ge h^7$ surviving $O(m/\log h)$ arbitrary binary quadratic additions (`84X`, `0/0/0/2 → 0/0/0/0`), plus error-tolerant $\Omega(h^2/\log h)$ distinct bottom pairs (`83X`).<br>• **Sharp $\Theta(\sqrt n)$ complex spectral-slot multi-slice NOF coupling** (jumping `83X`'s $n^{1/8}$ to exact order $\sqrt n$, matched by an exact **$2\sqrt n - 1$** cover on square field orders with suitable gauges, extended to $\ell_1$ norms, $r+1$ parties, and finite coefficient fields) + **`83F` quadratic-compression `PORT`** proving slice rank $R = O((1+\log D)^2)$ (`84X`), alongside $\Omega_q(\sqrt{\log|G|})$ unrestricted $\mathrm{SL}_2$ NOF rank (`82X`) and all-field Koszul border-rank $\ge s$ (`83X`). |
| **Lane `W`** *(Williams Algorithmic / Pair-CAPP & `THR ∘ THR`)* | • **CAMP-3 ENGINE — Depth-3 Margin-Free Pair-CAPP & Oracle-Free `NE`/`MAEXP` Separations (`84W`, `0/0/1/1 → 0/0/0/0`):** Margin-free deterministic Pair-CAPP for **depth-3 `THR/SYM ∘ AND ∘ THR`** at the **FULL $n^{3-\alpha}$ unfolded-wire budget** ($\rho < \alpha/10$, $\alpha/8$ bounded middle width, $\alpha/9, \alpha/7$ gate budgets); **100% oracle-free $\mathrm{NE} \not\subseteq A_Q$** (quasipolynomial bounded-depth common-prime-power modular circuits above thresholds with $2^{(\log n)^{o(1)}}$ moduli/table arities!), **oracle-free $\mathrm{MAEXP}$** escaping $D \cup A_Q$ i.o., and $\mathrm{MA}/1 \cap \mathrm{coMA}/1$ escaping $D$ directly!<br>• **Average-case superquadratic `THR ∘ THR` & `1/\varepsilon` Read-2:** Uniform constant-correlation $\Omega(n^{5/2}/\log^2 n)$ wires & $\Omega(n^{3/2}/\log^2 n)$ gates (`83W`), unrestricted $\Omega(n^{3/2})$ wires for `MOD_3 ∘ THR` on `IP` (`83W`), and inverse-linear $\varepsilon^{-1}$ certified disagreement for read-2 De Morgan bottoms (`84W`). |
| **Lane `F`** *(Formulas, Affine Flats & Influence)* | • **LANDMARK GENERALIZATION (`84F`, `0/0/1/2 → 0/0/0/0`):** Pure-power **$I^{\mathbb P}(f) = O_k(S^{1-\log_2\varphi})$** across **ALL fixed read-$k$ De Morgan formulas** and **ALL product probability distributions** ($\sum r_k^{m_i-1} d_i^q \le F(Ef)^q$, explicit $r_k = c k^{-240}$, giving $S^{\beta+o(1)}$ whenever $k\log(2k) = o(\log S)$ — matching Valiant's exponent up to a constant for every fixed read bound!), generalizing `83F`'s read-2 breakthrough and our Lean 4 certified `80F` package in [`palomar/readk_demorgan_influence/`](../../../palomar/readk_demorgan_influence/).<br>• **Cubic-image obstruction at $N^{1+o(1)}$** + **sharp $N^2$ signed-matrix KW spectral ceiling** (attained by parity!) + superquadratic bounded-double-merge $B_2$ bounds + $\Omega_{C,\gamma}(u^{5/2}/(\sqrt k\,t^2))$ fixed-cut unate bound (`84F`), alongside `83F`'s sharp $O(N^2/\log N)$ adaptive conditional-entropy ceiling. |
| **Lane `N`** *(Cutting Planes `R_k(CP)` & PSD Rank)* | • **Stretched-exponential poly-time multiplicatively robust PSD rank (`84N`, `0/0/0/1 → 0/0/0/0`):** Jumped `83N`'s $d^{\omega(1)}$ to **$2^{\Omega(d^{2/11})}$** (every fixed relative error $< 1/3$, with exact $2/11$ optimality for scalar-interval SOS!) and **$2^{\Omega(d^{2/37})}$** (relative error $1 - 1000/s^2 \to 1$), plus rank-6 oblique matrix & $2^{\Omega(r^2)}$ nondegenerate local minima barrier (`84N`) and zero-enumeration poly-time rank-3 $\Omega(\sqrt{\log N})$ (`83N`).<br>• **Adaptive fixed-$a=9$ `R_k(CP)` & $w^2$ semantic restarts (`84N`):** $V > G^{1/2}$ at fixed $a=9$ with an adaptive $q^3$-word stage before $q^{1/32}$ correlated ordered scores (+ strictness separation); unrestricted-depth $\log(2S) = \Omega(v/(k+1))$ and **$D\log(2S) = \Omega(v^2/w^2)$** (crushing `83N`'s $2^w$ factor!) + `STOP` at 2 dense comparisons + literals. |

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
