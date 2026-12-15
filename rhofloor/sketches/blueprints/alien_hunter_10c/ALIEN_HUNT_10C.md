# Alien Hunter #10C — Executive Debrief: "The `0.095` Thingy" & The Exact Ceiling of BOTH October 2026 Li–Li Counterexamples

> **Bottom Line Up Front:** Alien Hunter `#9A`'s quick `0.095` estimate (`log_2(157/147) ≈ 0.09495`) was **way too high** — by a factor of **`5×–36×`** for Braverman–He (`BH26`), and by **over two trillion orders of magnitude** for Zhang–Li–Li (`ZLL26`)! Worse for anyone trying to kill `AFKL` ($c = 1$), **NEITHER construction — nor *any* `BGS17`-style binary self-tensoring of *any* finite seed in all of mathematics — can ever exceed $c = 1/2$!** Every proof and number below is reproduced deterministically by [probe_alien10c.py](probe_alien10c.py) (`taskset -c 2 python3 -W error -B probe_alien10c.py`, `3.48s`, exit `0`, zero warnings, `0 / 11` unused top-level symbols), with complete derivations in [OCT2026_FORENSICS_10C.md](OCT2026_FORENSICS_10C.md). Zero `.lean` files were touched.

---

## 1. What Went Wrong With `#9A`'s `0.095` Estimate?

`#9A` paired two incompatible toy formulas: vertex squaring ($\log n_k \sim 2^k \log n_0$) and linear gap multiplication ($\gamma_k = \gamma_0^{k+1}$), giving $c = \log_2(157/147) \approx 0.09495$. In actual `BGS17` / `ZLL26` self-tensoring ($G_{j+1} = G_j \otimes G_j$):
1. The gap **squares** ($\gamma_j = \gamma_0^{2^j}$), rather than multiplying linearly. If vertices merely squared ($n_{j+1} = n_j^2$), the gap would be **polynomial** in $n$ — violating Leighton–Rao ($\gamma(n) \le O(\log n)$)!
2. Because minimum cross-terminal distance $\min_{i \ne i'} \operatorname{dist}_{G_j}(s_i, s_{i'}) \le \delta_0 = O(1)$ **never grows** under tensoring (Lemma 10C-3), the bipartite incidence cover at step $j$ **must** have girth $g_j = \Omega(b_j^2) = \Omega(b_0^{2 \cdot 2^j})$ to block cyclic shortcuts of length $b_j \delta_0 \ll b_j^2$.
3. By the Moore lower bound and `ZLL26` Lemma `lem:cover`, $\log m_{j+1} = \Theta(b_j^2) \log m_j$, so **$\log \log n_j$** (not $\log n_j$) doubles at each step with base factor $b_0^2$:
   $$\log \log n_j = 2^j \cdot (2 \log b_0) + O(j), \qquad \log \gamma_j = 2^j \log \gamma_0 \implies \boxed{c_{\mathrm{bin}}(\mathcal{S}_0) = \frac{\log \gamma_0}{2 \log b_0}}.$$
   Replacing $\log 2 = 0.6931$ by $2 \log b_0$ (plus `ZLL26`'s $j = 0$ constant $\log \Lambda$) slashes `0.095` dramatically!

---

## 2. Side-by-Side Forensic Breakdown: `BH26` vs. `ZLL26`

| Metric | Braverman–He (`BH26`, `arXiv:2610.10108`) | Zhang–Li–Li (`ZLL26`, `arXiv:2610.09367`) |
| :--- | :--- | :--- |
| **Core Mechanism** | Frobenius-twisted ($x \mapsto x^3$) self-dual deg-$4$ Reed–Solomon code on $\mathrm{PG}(2, 9)$ over $\mathbb{F}_9$ + causal orientation $\pi$ | 3-level HWZ completion-time graph ($h = 3, u = 5^8$) compiled to reversible $\mathbb{Z}$-CNOT circuit + temporal wire metric (Lean 4 verified) |
| **Alphabet** | $\mathbb{F}_9$ ($\mathrm{PG}(2, 9)$ requires odd composite $q \ge 9$) | Over $\mathbb{Z}$ $\implies$ simultaneous over **every** finite field & nontrivial finite abelian group |
| **Seed Graph Size** | Exact: `182` vertices, `735` physical edges, `157` sessions (`9` zero-pinned $C$, `9` junk $J$, out of `910` edges of $\mathrm{PG}(2,9)$) | Galactic existence: $\|E(H)\| \gtrsim 10^{2.04 \times 10^{12}}$ (Moore cover LB) to $\approx 10^{4.91 \times 10^{13}}$ (`lem:cover` bound); Lean proves existence without instantiating |
| **Exact Seed Distance $b_0$** | All `157` sessions have exact $\operatorname{dist}_G = 5$ (`33,572` length-$5$ paths); leaf-padded $b'_0 = 7$, $m'_0 = 1{,}049$ | Auxiliary $b_{\mathrm{aux}} = 5^8 = 390{,}625 > 24T = 314{,}928$; normalized wire graph $b_0 \ge 10^{6.11 \times 10^{12}}$ (Moore) / $10^{1.47 \times 10^{14}}$ (`lem:cover`) |
| **Exact Seed Gap $\gamma_0$** | Hop bound `157/147 = 1.068027`; **our MWU flow sandwich proves true gap $\in [1.068027, 1.071429]$** (within `0.32%` of `157/147`!). Nondet: `415/372 = 1.115591` | Wire gap $H_K / Q_K - 1 \le 1/(M+1) < 10^{-2.04 \times 10^{12}}$ (even smallest component $K$!); normalized $1 - \rho_0 \le 10^{-4.07 \times 10^{12}}$ (Moore) / $10^{-9.82 \times 10^{13}}$ (`lem:cover`) |
| **Proved `ZLL26` Eq. (26) Exponent** | **`0.002661`** (leaf-padded) / `0.003921` (raw) | **$\le 10^{-2.04 \times 10^{12}}$** (Moore min-comp) / **$\le 10^{-9.82 \times 10^{13}}$** (`lem:cover`); girth $n^{1-o(1)}$ halves to $c/2$ |
| **Sharp Binary Self-Tensoring $c_{\mathrm{bin}}$** | **`0.011964`** (leaf-padded) / **`0.020446`** (raw) | Still $\le 10^{-2.04 \times 10^{12}}$ (Moore) / $\le 10^{-9.82 \times 10^{13}}$ (`lem:cover`) |
| **Our Flat $r$-Layered Upgrade $c_{\mathrm{flat}}$** | `0.023929` (leaf-padded) / `0.040892` (raw) | Doubles the exponent ($\times 2$), still $< 10^{-2 \times 10^{12}}$ |
| **Paradigm Ceiling ($c_{\max}$, Binary)** | **`0.086456`** (leaf-padded $q \to \infty$) / **`0.158697`** (raw $q \to \infty$) | **`0.080482`** (impossible $D = 3$ oracle swap); **$2.65 \times 10^{-7}$** (parallel-depth $D = 12T$ oracle) |
| **Paradigm Ceiling ($c_{\max}$, Flat)** | `0.172913` (leaf-padded $q \to \infty$) / `0.317394` (raw $q \to \infty$) | `0.160964` (impossible $D = 3$ oracle swap) |

---

## 3. Five Key Forensic Discoveries

1. **Exact Explanation of Why `BH26` Starts at $q = 9$ (and Exact Koszul Ceiling $5/3$):**
   - Naive parity-check count on $\mathrm{PG}(2, q)$ at self-dual degree $d = (q-1)/2$ is $|E| - |E| = 0$; global sections exist only via algebraic syzygies.
   - For **all odd primes** ($q = 3, 5, 7, 11, \dots$), no nontrivial Frobenius automorphism exists, so $(X \cdot Y)$ cuts bidegree-$(d, d)$ polynomials down to exact dimension $(d+1)^3 / |E| \to 1/8 < 1/6$ (dead for every prime!). For **even** $q = 2, 4, 8, 16$, $d \ne q - 1 - d$ breaks self-duality and caps $\min(\dim W(d), \dim W(q-1-d))/|E| < 1/6$ (even $q = 16$ gives $772/4641 = 0.16634 < 1/6$!). Thus **$q = 9 = 3^2$ is the unique smallest field**.
   - Exact sparse RREF confirms $\dim_{\mathbb{F}_9} W = \mathbf{166}$ on the nose (untwisted gives `131 < 152`), and our exact one-line **Koszul–Hilbert Identity** (Theorem 10C-2) for all odd $q = r_1 r_2$ ($r_1, r_2 \ge 3$) proves:
     $$N_{\mathrm{ret}}\!\left(r_1, r_2, \frac{q-1}{2}\right) = \frac{|E(\mathrm{PG}(2, q))|}{4} - \frac{(r_1 + r_2)(q^2 + 1)}{8} < \frac{|E|}{4}.$$
     Hence `BH26` on $\mathrm{PG}(2, q)$ can **never** beat $\gamma_0 < 5/3$ (raw) or $7/5$ (leaf-padded), capping its binary self-tensoring exponent at **$0.1587$** (raw) / **$0.0865$** (leaf-padded). Even global self-orthogonality ($\dim W \le |E|/2$) caps $\mathrm{PG}(2, q)$ at $0.2211$ (padded binary) and Feit–Higman girth-$16$ octagons $\mathrm{GO}(q, q)$ at $0.3061$ (padded binary).

2. **Exact Verification of `BH26` Causal Protocol & Tightness of `157/147`:**
   - Directly parsed `R` (`175` edges) and `pi` (`182` vertices) from `a1-missing-proof.tex`, verified $d^-(v) = d^+(v) = 5$ and $d_C^+(v) = d_J^-(v)$ for all `182` vertices, and simulated `157/157` basis decodings over $\mathbb{F}_9$ with zero errors in `0.03s`.
   - Solved a primal–dual length-$5$ multicommodity flow on the `33,572` length-$5$ paths: $0.933333 \le R_{\mathrm{flow}} \le 147/157 = 0.936306$, proving the true coding gap of `BH26` lies in `[1.068027, 1.071429]` — **no hidden larger MCF gap exists**.

3. **Live `ZLL26` Compiler Audit & Why Its Exponent Is $< 10^{-2 \times 10^{12}}$:**
   - Compiled HWZ($h=0, q=5$, `52` vertices, `71` edges) live through `ZLL26`'s exact reversible integer compiler ($N = 157, M = 1{,}932, g_F = 12$) and verified $LUJ = I_5$, signed swap $(z, s, y) \mapsto (z, -y, s)$ on nonzero workspace $z$, exact temporal balance $\sum \alpha_e = N(M+1)$, and split subcubic degree $3$.
   - The margin $24 T < b_{\mathrm{aux}}$ first passes at $h_{\min} = 3$ ($314{,}928 < 390{,}625$), where the 3-level HWZ cover recursion blows up to $m_H \ge 10^{2.04 \times 10^{12}}$ edges (Moore LB) / $10^{4.91 \times 10^{13}}$ (`lem:cover`). Because the global gate horizon $M + 1 > 12 m_H$ enters every strand's baseline $h_j \ge M + 1$, even the smallest conceivable component has $(H_K / Q_K) - 1 < 10^{-2.04 \times 10^{12}}$.

4. **The `ZLL26` Backward-Step Bypass Wall ($c_{\max}^{\mathrm{ZLL,bin}} \le 0.08048$):**
   - Even replacing HWZ by an oracle with zero workspace, zero cut gates, and compressed parallel depth $D_{\mathrm{depth}}$, any single unit-span backward wire avoids the cut set at additive cost $+2$ (`main.tex:255`), hard-capping designated excess at $+2$. Since a $2 \times 2$ signed swap requires $\ge 3$ elementary transvections ($D_{\mathrm{depth}} \ge 3$, $b_0 \ge 4$), $\gamma_0 \le 1 + \frac{1}{D+1} \le \frac{5}{4}$, capping `ZLL26` at $c_{\mathrm{bin}} \le \frac{\log(5/4)}{2\log 4} = \mathbf{0.08048}$ (and $2.65 \times 10^{-7}$ at `ZLL26`'s $D \ge 12T$).

5. **Universal $c \le \frac{1}{2}$ Ceiling for *Every* Binary Self-Tensoring Construction (Theorem 10C-4):**
   - Among **all** binary tensor addition chains $G_t = G_p \otimes G_q$ with girth $g_t = \Theta(b_t)$, balanced self-squaring ($G_{j+1} = G_j \otimes G_j$) is **uniquely optimal** with heavy-parent spine factor $2.000$ (beating 3-step `2.500`, Fibonacci `2.618`, and sub-polylog fixed-base `∞`).
   - Combined with the universal single-vertex cut bound ($\gamma_0 \le b_0$ for *any* seed, even nonlinear or weighted), **every binary self-tensoring family satisfies $c_{\mathrm{bin}} = \frac{\log \gamma_0}{2\log b_0} \le \mathbf{\frac{1}{2}} < 1$** (and near-linear girth $c' \le \mathbf{\frac{1}{4}}$).
   - Our **Flat $r$-Layered Tensoring Upgrade** (Theorem 10C-5: one constant-degree $r$-partite cover of girth $2 r b_0^r$) removes the spine factor $2$ to achieve $c_{\mathrm{flat}} = \frac{\log \gamma_0}{\log b_0}$, yet our random-cut bound ($m_0 \ge 3 k_0 \implies \gamma_0 \le b_0 / 3$) still keeps $c_{\mathrm{flat}} \le 1 - \frac{\log 3}{\log b_0} < 1$ for every fixed finite seed!

---

## 4. Strategic Verdict on Wall I (`AFKL`)

- **`AFKL` IS COMPLETELY ALIVE!** Neither `BH26` ($c_{\mathrm{actual}} \approx 0.012$–$0.020$, $c_{\max} = 0.086$–$0.159$), nor `ZLL26` ($c_{\mathrm{actual}} < 10^{-2 \times 10^{12}}$, $c_{\max} \le 0.0805$), nor *any* `BGS17` binary self-tensoring of *any* finite seed ($c \le 0.500$) comes remotely close to the `AFKL` death line $c = 1$ ($\Theta(\log n)$ coding gap).
- **Direct Circuit Route (`OpenAI2026Fourier`):** As `BH26` (`1-introduction.tex:42-45`) notes, OpenAI's September 2026 sub-$(n\log n)$ exact Fourier circuits yield a *direct* (non-tensored!) linear coding gap via `AFKL19` in reverse (initial $\delta \approx 10^{-13}$, follow-up DFT exponent aiming at $1/2$). Pushing $\alpha(n)$ to $c = 1$ ($\Theta(\log n)$) on undirected graphs is **literally blocked by constructing $O(n)$-size circuits for the DFT / cyclic shift** — no finite-seed tensoring shortcut can reach it!
- **Next Target for Wall I:** Stop targeting exact/constant Li–Li ($\alpha = O(1)$, permanently dead) and target **Sub-Logarithmic Li–Li**: proving $\alpha(n) = O((\log n)^{1 - \delta})$ (even $\delta = 10^{-6}$, or $o(\log n)$!) still implies $\Omega(n (\log n)^\delta) = \omega(n)$ circuits via `AFKL19`. The exact shared weakness exposed by `BH26` (girth-vs-syzygy tension) and `ZLL26` (backward-bypass dilution) is that **short cross-terminal mixing forces high girth to pay an exponential vertex tax**, leaving $c = 1/2$ as the natural barrier for all known seed-based constructions.
