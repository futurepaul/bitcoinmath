# P vs. NP Altitude Map — The Camp 1–5 Framework

> **Living Compass:** Where our five complexity-theory research lanes (`S`, `X`, `W`, `F`, `N`) sit on the mountain from textbook lower bounds to $P \neq NP$, what barriers guard each camp, and what it takes to break cleanly into **Camp 3** and beyond.
>
> **Last updated:** 2026-12-21 (Post-Round 87 `7a41398` + Lean 4 `CampWishlist` `fcad79e`; **8 consecutive `5-for-5` `0 P0 / 0 P1` landed Astra summit sweeps** — `43` consecutive landed seams audited clean, including catching & repairing a real P1 in `87X v1` via a fresh re-audit!).
>
> **Formal Lean 4 Wishlist Mirror:** See [`rhofloor/CampWishlist/README.md`](../../CampWishlist/README.md) (`fcad79e`) — zero-`sorry` Lean 4 (`v4.36.0`) core & summit wiring (`P=NP ⇒ NP=coNP`, Cook–Reckhow 1979, Karchmer–Wigderson 1990, Williams–IKW `CAPP ⇒ NEXP ⊄ C`) plus **20 explicitly Camp-tagged `sorry`s** (`9 × [CAMP 3]`, `6 × [CAMP 4]`, `5 × [CAMP 5]`) mapping our exact tracks to $P \neq NP$.

---

## The Five Camps (Sea Level to Summit)

### Camp 1 — Classic 1980s–2000s Models *(Cleared)*
- **Models:** `AC^0`, `AC^0[p]` (prime modulus), monotone circuits, read-once formulas, ordinary Resolution.
- **Status:** Well behind us.

---

### Camp 2 — Active Research Frontier (`2024–2026` STOC / FOCS / CCC Territory) *(Where We Are Now)*
Publishable, research-grade theorems right on the edge of active open problems — each verified by independent hostile `Astra-6.3 (xhigh)` summit audits (`0 P0 / 0 P1`) and exact mutation-tested Python witnesses (plus Lean 4 verification for flagship theorems):

| Lane | Audited Frontier Milestones (Through Round 87 `7a41398`) |
| :--- | :--- |
| **Lane `S`** *(Proof Complexity & Algebraic Permanent)* | • **Switch-tree-free, per-line foreign-space unrestricted-depth DAG `Res(MOD_6)` bounds (`87S`, 0 findings on §§1–3!):** Completely **eliminates `86S`'s switch naming-tree assumption** ($2b$-round parallel-bundle halving builds switched trees automatically) AND replaces global foreign spaces with **independently chosen dimension-$r$ foreign spaces per line** via Steering + Cross-Prime Erasure, proving $(\log(2S)+h+r+1)(r+1)^{3+4a} = \Omega_b(n)$ at arbitrary depth and switch count!<br>• **6-pair permanent 5-link frontier (`87S`) + all 5-pair block-upper-triangular & 7-column dense audit (`86S`):** Proves any surviving 6-pair obstruction requires $\ge 5$ links and 2 or 3 sources (enumerating all 15 minimum 5-link shapes, solving 2 theoretically, and verifying all 491,520 signed single-entry instances / 6,881,280 permanent residues), building on `86S`'s closure of all 5-pair block-upper-triangular coupling and 254-case 7-column audit. |
| **Lane `X`** *(3-Party NOF & `AC^0[6]`)* | • **Active `AC^0[6]` gates jump `h^{7/5} → Ω(h^{3/2})` (and `Ω(h^2)` at `p=1`) + sharp `Θ(h log^2 h)` wire ceiling (`87X v2`):** Two-rate tilted coupling ($\mathbb E_{p/4} 2^f \le 2^{\mathbb E_p f}$) + complete structural inverse theorem ($J_r+I_r$ stripe necessity witness) + dense full-rank $3m^2$-dim background family drive active gates to **$\Omega(h^{3/2})$**, while establishing a sharp **$\Theta(h\log^2 h)$** ceiling for weighted Fourier-direction wire tests (matching `86X`'s clean $\Omega_{w,\rho}(h\log^2 h)$).<br>• **Multi-slice $\mathrm{SL}_2$ $\Omega(N^{1/3})$ & superlogarithmic $\Omega_Q(d\log(N/d))$ Latin-union NOF rank (`87X v2`):** Explicit multi-slice $\mathrm{SL}_2$ $\Omega(N^{1/3})$ shared support rank (1 reloadable pair per term), universal $\Omega(\sqrt N)$ single-slice Latin incident-rank tradeoff, deterministic order-$2n$ hard Latin construction, and **superlogarithmic fixed-field support rank $\Omega_Q(d\log(N/d))$** on typical regular unions of $d$ Latin graphs vs. $\log d + O(1)$ randomized NOF! |
| **Lane `W`** *(Williams Algorithmic / Pair-CAPP & `THR ∘ THR`)* | • **CAMP-3 ENGINE — Mixed Bilinear Stars, Prob-CRT Through Binary Rank $O(n^{2-\gamma})$, & Faster Quasipoly-Escaping `MA` (`87W`):** Sparse count lemma ($O(\sqrt{sH})$ prob. degree), mixed bilinear stars ($n^{2-\alpha}$ stars $\times n^2$ votes at rank $r \le n^{\alpha/2}$), deterministic certificate for $n^{5/2-\alpha}$ random-sign thresholds, **probabilistic CRT through binary rank $O(n^{2-\gamma})$** (+ tight $\Theta(\sqrt{mk})$ prob. ternary degree), and faster advice-free quasipoly-escaping `MA` ($T(n)=E(b_{i+2})$ below every $E(\exp_2^{(L)}((\log^{(L-1)} x)^c))$) — extending `86W`'s shared-star $\mathbb F_3$ residualization past $2^p$.<br>• **STANDOUT `86F → 87W` PORT — Read-Free $O_R(S^\beta)$ Sensitivity Moments (`87W`, 0 findings on §6!):** An 8-line double-flip square inequality proves completely **read-independent $O_R(S^\beta)$ sensitivity moments for every fixed $R \ge 4$** and $I_f = O(S^\beta F(Ef))$ on aligned spines & disjoint compositions, wired straight into certified disagreement! |
| **Lane `F`** *(Formulas, Affine Flats & Influence)* | • **$\Lambda$-Free Certified Strong KW, $2^{O(1/\alpha)}$ Padded Degree Reduction, Multi-Spine Influence, & $W \ge u^{2+\epsilon}$ Addressing (`87F`):** Eliminates `86F`'s projection loss $\Lambda$ for certified strong KW protocols allowing adaptive joint polynomial measurements (retaining $\Omega(N^{9/4}/\log N)$ for affine measurements); establishes **$2^{O(1/\alpha)}$ degree reduction** for balanced padded products (bypassing `86F`'s proportional-allocation wall); extends iterated 8th-moment influence across **incompatible spines**; pushes multiscale damped-Fejér threshold addressing past $u^2$ to **$W \ge u^{2+\epsilon}$** — building on `86F` (`0/0/0/0 SOUND`) & `85F`. |
| **Lane `N`** *(Cutting Planes `R_k(CP)` & PSD Rank)* | • **Sharp $d = \Omega(\mathcal L^4 / \log^2 \mathcal L)$ PSD Barrier & Termwise-Dominated Degenerate Cones (`87N`) + `2^{\Omega(d^{1/4})}` Heat-Flow PSD (`86N`):** Proves `86N`'s landmark **$2^{\Omega(d^{1/4})}$** ($= 2^{\Omega(\sqrt n)}$) Boolean heat-flow robust PSD rank exponent is tight up to $\log\log$ under uniform restriction loss ($d = \Omega(\mathcal L^4 / \log^2 \mathcal L)$) + commuting-ensemble compression barrier; extends bounded relative-error PSD approximation to all **termwise-dominated degenerate cones** (including order-6 singular non-SOS forms).<br>• **Unrestricted-Precision Shared-Score `R_k(CP)` & Sharp $q\log q + O(q)$ Pattern Cost (`87N`):** Upgrades `86N`'s 2-comparison selector parity to **unrestricted precision** with shared $v^g$-dimensional Bob scores and sparse lists ($V > v^{av}$ whenever $48a+16b+g+4 < H$) + sharp $q\log q + O(q)$ joint-pattern cost for opposite linear faces! |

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
