# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-20 (Post-Round 82 `e3f6411`; **3 consecutive `5-for-5` sweeps** — `18-for-18` consecutive `0 P0 / 0 P1` independent `Astra-6.3 (xhigh)` hostile summit audits!).

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 82 `e3f6411`) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity & Algebraic Permanent)* | • **Self-contained** syntactic `Res(MOD_6)` DAG depth–size tradeoff **$D\log(2S) = \Omega(N^2/\log^2 N)$** (`82S`, `0/0/1/0 → 0/0/0/0` — so $D \le N^{2-\varepsilon} \implies S = 2^{\Omega(N^\varepsilon/\log^2 N)}$!).<br>• Exact $O(b^2 \log b)$ ceiling of the `78S` abstract purchase game (`82S`), proving `81S`'s $\Omega(n^2 \log n / (\log\log n)^2)$ hit its sharp wall.<br>• All-$d$ 3-base $\mathbb F_3$ permanent through block size 4 + Triangular Flag Theorem + dimension-free Koszul product lemma supporting **3 unrestricted columns** (`80S`–`82S`). |
| **Lane `X`** *(3-Party NOF & `AC^0[6]`)* | • Explicit non-Abelian $\mathrm{SL}_2(\mathbb F_s)$ exact 3-party NOF rank jumped from $\Omega(\log\log N)$ (`80X`) $\to$ $\Omega_q((\log|G|)^{1/5})$ (`81X`) $\to$ **$\Omega_q(\sqrt{\log|G|})$** (`82X`, `0/0/1/2 → 0/0/0/0`!), with non-Abelian corner bounds $N^{-1/3-o(1)} \le \delta_{\max} \le 2^{-\Omega(\sqrt{\log N})}$.<br>• Full-polar / arbitrary-parity depth-3 `AC^0[6]` bounds + **unrestricted** polynomial-size exact depth-3 `AC^0[6]` needing $\Omega(h^2/\log h)$ distinct bottom pair ANDs (`82X`).<br>• Sharp NOF rank-2 Walsh-slice rigidity obstruction (`82X`). |
| **Lane `W`** *(Williams Algorithmic / Pair-CAPP & `THR ∘ THR`)* | • **Margin-free** deterministic Pair-CAPP for `SYM ∘ THR` (including `MAJ ∘ THR`) with $n^{3-\alpha}$ wires or $n^{2-\alpha}$ gates in **$2^{n-k}\mathrm{poly}(n,b)$** ($k = \lfloor n^{\alpha/16} \rfloor$) via self-contained division-free Coppersmith–Winograd over $\mathbb Z/2^{p+1}\mathbb Z$ (`82W`, `0/0/1/2 → 0/0/0/0`!).<br>• Explicit P function requiring **$\Omega(n^{5/2}/\log^3 n)$ wires and $\Omega(n^{3/2}/\log^3 n)$ bottom gates** for unrestricted real-weight `THR ∘ THR` (`82W`).<br>• Margin-promised Pair-CAPP up to $K = o(n)$ in $2^{(\nu+o(1))n}$ (`81W`) + near-linear mass $m = o(n/\log^{10+c} n)$ separated low-rank digits + damped-evolution `81F` transfer (`82W`). |
| **Lane `F`** *(Formulas, Affine Flats & Influence)* | • Sharp golden-ratio total influence $\beta^* = 1 - \log_2 \varphi \approx 0.3058$ for ALL unrestricted read-$k$ De Morgan formulas up to $k = o(\log S)$ (`80F` — **Lean 4 certified in [`palomar/readk_demorgan_influence/`](../../../palomar/readk_demorgan_influence/)**!).<br>• Pure-power **$O(S^\beta)$** read-2 influence on arbitrary-length paths of fixed nesting depth under arbitrary product laws (`82F`, `0/0/1/1 → 0/0/0/0`).<br>• **Probabilistic $O(N \log^3 N \log\log N)$ $B_2$ formula with max constant flat dim $O(\log^2 N)$** (`82F`, proving constant flats die right past $N\log N$!) + $c < \frac{53}{79}\ln 2 \approx 0.4650$ lower bound (`82F`). |
| **Lane `N`** *(Cutting Planes `R_k(CP)` & PSD Rank)* | • **Polynomial-time explicit** (zero enumeration!) positive integer matrix family of ordinary rank $d = \Theta(\log N)$ with **exact real PSD rank $d^{\omega(1)}$** (`82N`, `0/0/1/1 → 0/0/0/0`!).<br>• Planar spectrahedral shadow boundary degree $2^{\Omega(r^2)}$ on a short real arc + full-varying quartic $\Theta(r^4)$ barrier (`82N`) + Gauss AGM $O(\log\log(1/\varepsilon))$ exponential tangent slack (`81N`).<br>• Transversality-free $V > G^\nu$ width-$k$ `R_k(CP)` for $k$ independent arbitrary comparisons whenever $a > k(1+\nu)$, reaching $k = \log q$ at $a = 2k$ (`82N`). |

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
