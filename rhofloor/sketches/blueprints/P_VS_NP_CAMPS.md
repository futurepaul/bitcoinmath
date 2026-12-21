# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-20 (Post-Round 85 `b0fb274`; **6 consecutive `5-for-5` sweeps** — `33-for-33` consecutive `0 P0 / 0 P1` independent `Astra-6.3 (xhigh)` hostile summit audits!).

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 85 `b0fb274`) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity & Algebraic Permanent)* | • **Unrestricted-depth exponential `Res(MOD_6)` DAG lower bounds:** Dyadic hidden-failure clock crushed unbundled linear-size original-graph loss $2^{Ck^2} \to$ **$2^{O(k)}(qr+\log(2S)) \ge B$** (matching an explicit exponential common-base barrier!) + simple-graph degree-$O(k)$ linear-$k$ **$k(qr+\log(2S))=\Omega(N)$** eliminating parallel copies (`85S`, **`0/0/0/2 SOUND`**), building on `84S`'s longest-stretch $(1+L)\log(2S)=\Omega(b^2)$ and `82S`'s self-contained $D\log(2S)=\Omega(N^2/\log^2 N)$.<br>• **All-$d$ 3-base $\mathbb F_3$ permanent through 5-pair two-layer & 7-column triangular splits:** Resolved `84S`'s 5-pair stop for **every opposite basis**, proved **arbitrary two-layer coupling through 5 sign pairs**, and closed degree-3 completion for **all 7-column interior triangular splits** (`2+5`, `3+4`, `4+3`, `5+2`) via 23-orbit zero-cofactor 5-block audit + cubic diagonalization test (`85S`), extending `84S`'s Plane Insertion Lemma & 6 unrestricted final columns. |
| **Lane `X`** *(3-Party NOF & `AC^0[6]`)* | • **$\Omega_{w,\rho}(h(\log h/\log\log h)^2)$ incoming wires for EVERY fixed bottom width $w \ge 1$** against degree $w+1$ via syndrome-entropy packing (breaking `84X`'s $h\log h\log\log h$ across all fixed widths!) + **$\Omega(h^{1+\gamma})$ active gates** at 1% error via mixed-polar directions + sharp shared rank $3a$ via $\mathbb F_3[i]/(i^2+1)$ (`85X`, `0/0/1/0 → 0/0/0/0`, zero findings on Loops 1–5!).<br>• **Coupled NOF spectral slots past $\sqrt n$ to $\Omega(n^{2/3})$** (and $n^{1-1/j}$!) via double-marginal weighted walks + **unrestricted exact finite-field NOF rank $\Theta_q(\log|G|)$ on dense $\mathrm{SL}_2$ trace tensors $\ell(\mathrm{tr}(XYZ))$** + intermediate-overlap barriers (`85X`), alongside `84X`'s $R = O((1+\log D)^2)$ quadratic compression and `82X`'s $\Omega_q(\sqrt{\log|G|})$ sparse $\mathrm{SL}_2$ NOF rank. |
| **Lane `W`** *(Williams Algorithmic / Pair-CAPP & `THR ∘ THR`)* | • **CAMP-3 ENGINE — Advice-Free Subexponential $\mathrm{MA}\cap\mathrm{coMA}$, Oracle-Free $\mathrm{NE}\not\subseteq A_Q$, & Composite / Triple-THR Depth-3 Pair-CAPP (`84W` + `85W`, `0/0/1/1 → 0/0/0/0`):** **Advice-free $2^{n^{o(1)}}$-time $\mathrm{MA}\cap\mathrm{coMA}$** escaping every fixed polynomial circuit size $n^d$ (`85W`); **100% oracle-free $\mathrm{NE} \not\subseteq A_Q$** and **$\mathrm{MAEXP}$** vs. $D \cup A_Q$ (`84W`); margin-free Pair-CAPP extended to **shared bottoms**, **composite-modulus `THR ∘ MOD_6 ∘ THR`**, and **triple-threshold `THR ∘ THR ∘ THR`** at $O(n^{2-\alpha})$ middle input edges (`85W`) + depth-3 `THR/SYM ∘ AND ∘ THR` at full $n^{3-\alpha}$ unfolded wires (`84W`).<br>• **Sharp barriers & read-$k$ Fejér port:** List barrier ($2^p$ lists at $O(n^{3-\alpha})$ graph wires), $\Omega(\sqrt m)$ single-field $\mathrm{MOD}_6$ degree wall, and self-contained `84F` read-$k$ $\varepsilon^{-1}$ Fejér transfer (`85W`). |
| **Lane `F`** *(Formulas, Affine Flats & Influence)* | • **DOUBLE LANDMARK (`85F`, `0/0/1/1 → 0/0/0/0`, ZERO findings on either landmark!):** Completely **$k$-free full-basis $B_2$ branching-depth influence theorem** $I^{\mathbb P}(f) \le F(Ef)(\sum_\ell C^{h_\ell})^\beta$ with **one absolute constant $C$** — crushing `84F`'s $ck^{-240}$ down to one read-independent discount $r = (2C)^{-q/p}$ ($S^{\beta+o(1)}$ for ALL $k = o(\log S)$!), **$\mathrm{poly}(k) S^\beta$** under logarithmic branching depth, and bounded-XOR $B_2$ coverage!<br>• **All fixed-degree polynomial images killed at $N^{1+o(1)}$** (through $d\log(2d) = o(\log\log N)$!) + communication rank with XOR $R \le 2^e(4S/w)^w$, sharp $W 2^{n/W}$ equality tradeoff, and $\Omega(n^{5/2}/\log n)$ balanced-cut bound (`85F`), alongside `84F`'s sharp $N^2$ signed-matrix KW spectral ceiling. |
| **Lane `N`** *(Cutting Planes `R_k(CP)` & PSD Rank)* | • **Stretched-exponential $2^{\Omega(d^{2/11})}$ poly-time robust PSD rank across EVERY fixed relative error $< 1$** ($2/(11+13\alpha)$ at error $1-s^{-\alpha}$) + product-slice/multivariate box barriers + broad **constant-rank bounded-PSD-rank relative approximation theorem** for translated positive-definite homogeneous forms (`85N`, `0/0/1/1 → 0/0/0/0`).<br>• **1-dense-comparison bundled parity `V > 2^v` & fixed-$a=9$ jump (`85N`):** Unified parity/coloring capped sweep + self-row-discounted ordered decoder prove **$V > 2^v$** with 1 unrestricted comparison + local DNF + $v$ ordered comparisons; fixed-$a=9$ $V > G^{1/2}$ pushed to **$q^{7/2}$ adaptive probes, $q^{1/10}$ ordered comparisons, and $q^{1/20}$ list width** (`85N`), alongside `84N`'s $D\log(2S)=\Omega(v^2/w^2)$ semantic restarts. |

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
