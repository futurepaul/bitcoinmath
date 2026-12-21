# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-20 (Post-Round 83 `4d9cf82`; **4 consecutive `5-for-5` sweeps** — `23-for-23` consecutive `0 P0 / 0 P1` independent `Astra-6.3 (xhigh)` hostile summit audits!).

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 83 `4d9cf82`) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity & Algebraic Permanent)* | • **Unrestricted-depth exponential `Res(MOD_6)` DAG lower bound** $2^{Ck^2}(qr+\log(2S)) \ge B$ for lines with $\le r$ dense scores + $k$-edge tails (`83S`, `0/0/0/1 → 0/0/0/0`), plus self-contained $D\log(2S) = \Omega(N^2/\log^2 N)$ for unrestricted syntactic `Res(MOD_6)` (`82S`) and weighted-separator restart $P\log(2S_*) = \Omega(b^2)$ (`83S`).<br>• **Complete all-$d$ 3-base $\mathbb F_3$ permanent closure through block size 5** (all 349 exceptional orbits verified via filtered dual Taylor/deletion homology!), up to **5 unrestricted columns**, and **arbitrary upper-triangular coupling through 4 sign pairs** (`83S`). |
| **Lane `X`** *(3-Party NOF & `AC^0[6]`)* | • **$\Omega_\rho(h\log h)$ unrestricted `AC^0[6]` middle-layer incoming wires** at any constant correlation $\rho > 0$ (arbitrary sharing!) + error-tolerant $\Omega(h^2/\log h)$ distinct bottom pairs up to $\delta \le 1/(8(1+S))$ (`83X`, **`0/0/0/0 SOUND`** first pass!).<br>• **Multi-slice $\Omega(n^{1/8})$ restricted NOF rank** via four-cell spectral coupling escaping `82X`'s Walsh-slice rigidity barrier (field-independent, border-rank stable, `83X`), plus $\Omega_q(\sqrt{\log|G|})$ unrestricted $\mathrm{SL}_2(\mathbb F_s)$ NOF rank (`82X`) and off-diagonal $\mathrm{SL}_2^2$ diagnosis of the $\sqrt{\log N}$ moment wall (`83X`).<br>• **All-field Koszul border-rank $\ge s$** via Hall-matching/diagonal-perturbation intersection (`83X`). |
| **Lane `W`** *(Williams Algorithmic / Pair-CAPP & `THR ∘ THR`)* | • **Margin-free deterministic Pair-CAPP for arbitrary rational `THR ∘ THR`** at $n^{2-\alpha}$ gates ($2^{n-k}\mathrm{poly}(n,b)$, $k = \lfloor n^{\alpha/64}\rfloor$, `83W`, `0/0/2/1 → 0/0/0/0`!) + `SYM ∘ THR` at $n^{3-\alpha}$ wires (`82W`).<br>• **Completely self-contained Williams non-natural $E^{NP}$ separation** (polynomially many adaptive NP queries escaping BOTH `SYM ∘ THR` [$O(n^{3-\alpha})$ wires] AND arbitrary real-weight `THR ∘ THR` [$O(n^{2-\alpha})$ gates] i.o., `83W`!).<br>• **Uniform constant-correlation $\Omega(n^{5/2}/\log^2 n)$ wires & $\Omega(n^{3/2}/\log^2 n)$ gates** for real-weight `THR ∘ THR` & `SYM ∘ THR`, plus **unrestricted $\Omega(n^{3/2})$ wires** for `MOD_3 ∘ THR` predicting `IP` at 1% error (`83W`). |
| **Lane `F`** *(Formulas, Affine Flats & Influence)* | • **LANDMARK COMPLETE RESOLUTION:** Pure-power **$I^{\mathbb P}(f) = O(S^{1-\log_2\varphi})$** across **ALL unrestricted read-2 De Morgan formulas** and **ALL product probability distributions** (zero log factor, zero depth/balance/bias caveats — matching Valiant's $\Omega(S^{1-\log_2\varphi})$ up to a constant factor! `83F`, `0/0/1/2 → 0/0/0/0`, zero findings on §§1–3!), upgrading our Lean 4 certified `80F` package in [`palomar/readk_demorgan_influence/`](../../../palomar/readk_demorgan_influence/).<br>• **Quadratic-image obstruction** at $N 2^{O(\sqrt{\log N\log\log N})}$ + sharp **$O(N^2/\log N)$ adaptive conditional-entropy counting ceiling** (with robust $\Omega_\delta(N^2/\log N)$ separation) + structured $\Omega_C(u^{5/2}/(k^{3/2}t^3))$ parity/unate superquadratic bound (`83F`). |
| **Lane `N`** *(Cutting Planes `R_k(CP)` & PSD Rank)* | • **Multiplicatively robust poly-time explicit $d^{\omega(1)}$ PSD rank** surviving EVERY fixed relative error $< 1/3$ (sharp!) for $C=8$ and **$1 - 1000/s^2 \to 1$** for $C=8s^2$ (`83N`, `0/0/1/1 → 0/0/0/0`!).<br>• **Zero-enumeration poly-time ordinary rank-3** positive integer family with **robust PSD rank $\Omega(\sqrt{\log N})$** (`83N`), plus $2^{\Omega(r^2)}$ planar shadow boundary degree (`82N`) and Gauss AGM $O(\log\log(1/\varepsilon))$ slack (`81N`).<br>• **Fixed-$a=9$ growing-width `R_k(CP)`:** $V > G^{1/2}$ for 1 unrestricted comparison + **$q^{1/32}$ correlated ordered scores**, plus semantic DAG restart tradeoff $D\log(2S) = \Omega(v^2/(w^3 2^w))$ for width-$w$ true certificates (`83N`). |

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
