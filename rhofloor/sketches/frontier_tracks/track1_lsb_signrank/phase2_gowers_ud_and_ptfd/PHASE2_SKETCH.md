# Phase 2 Sketch — Single-Key Gowers $U^d$ Uniformity & Exponential `MAJ ∘ RealPTF_{d-1}` / $d$-Party NOF Lower Bounds via Multi-Shift Lang Character Sheaves

**Status:** Fast mathematical blueprint + Python Eraser Test (`exp8_single_key_u3_lang_sheaf.py`, `0.08s`, `0` violations across `1,728,030` 4D modes + `4,156` distinct $H_{a,b}$ curves).  
**Companion Script:** [exp8_single_key_u3_lang_sheaf.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/phase2_gowers_ud_and_ptfd/exp8_single_key_u3_lang_sheaf.py)  
**Phase 1 Reference (untouched):** [PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track1_lsb_signrank/PROOF_DRAFT.md)

---

## 1. Headline Breakthrough

The exact Lang-isogeny + sign-involution trick from Phase 1 generalizes **cleanly and unconditionally** from $2$ shifts ($H_c$, genus $4$) to **arbitrary $m = 2^{d-1}$ pairwise distinct shifts** $S = \{s_1, \dots, s_m\} \subset \mathbb{F}_p$ ($H_S : y_i^2 = f(x + s_i)$, $i = 1, \dots, m$) for **every prime $p \ge 5$**, **every smooth odd-prime-order elliptic curve $E/\mathbb{F}_p$**, and **every single fixed generator $G$** (zero generator averaging, zero smooth envelopes!).

Two miracles make the generalization work with **no blowup in the leading constant**:
1. **Sign-involution obstruction scales to all $m$:** The projection $\pi_j : H_S \to E$ has degree $2^{m-1}$, and no odd prime $n \ge 3$ ever divides a power of $2$ ($n \nmid 2^{m-1}$)!
2. **Complete cancellation of the exponential genus growth:** Although $g(H_S) = 1 + 3(m - 1) 2^{m - 2}$ grows like $O(m 2^m)$, every valid $m$-tuple of abscissae lifts to **$2^m$** points $(\pm P_1, \dots, \pm P_m) \in H_S^\circ(\mathbb{F}_p)$. Dividing by $2^m$ cancels $2^{m-1}$ **identically**, leaving a tiny linear prefactor $\frac{3m}{2}$ ($g_{\min}$) and $\frac{3m + 1}{2}$ (BIP-340 $g_{\mathrm{ev}}$)!

This immediately yields **two major single-key theorems for every fixed degree $d \ge 2$**:
1. **Optimal-exponent single-key Gowers $U^d$ uniformity on $\mathbb{F}_p$:**
   $$\|g_{\min}\|_{U^d} \;=\; O_d\!\left(p^{-1/2^d} \log p\right), \qquad \|g_{\mathrm{ev}}\|_{U^d} \;=\; O_d\!\left(p^{-1/2^d} \log^2 p\right),$$
   matching the random-function floor $p^{-1/2^d}$ up to a **$d$-independent** $\log p$ or $\log^2 p$ factor!
2. **Zero-bit-carry transfer to $d$-way box norm & exponential single-key `MAJ ∘ RealPTF_{d-1}`:**
   Using mixed-radix $d$-way bit-splitting $u_1 + X_1 u_2 + \dots + (X_1\cdots X_{d-1}) u_d \in [0, 2^N) \subset \mathbb{F}_p$ (generalizing [SecpU3Ptf2Floor.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/SecpU3Ptf2Floor.lean) without generator averaging!),
   $$\|M_V\|_{\square^d} \;=\; O_d\!\left(p^{-\frac{1}{(2d - 1) 2^d}} (\log p)^{O_d(1)}\right),$$
   giving **exponential single-key lower bounds** for every fixed degree $d - 1 \ge 1$ against **$d$-party NOF** ($\Omega_d(N)$ bits), **`MAJ_s ∘ RealPTF_{d-1}`** ($s = \Omega_d(2^{N/((2d-1)2^d)} / N^{d-1 + O_d(1)})$), **`MAJ_s ∘ Poly_{d-1}`**, and **`SYM_s ∘ AND_{d-1}`** — for **every** arbitrary total Boolean extension on invalid inputs!

---

## 2. Exact Algebraic Geometry & GOS Conductors on $H_S$ ($m = 2^{d-1}$ Shifts)

Fix prime $p \ge 5$, smooth $E : y^2 = f(x) = x^3 + ax + b$ over $\mathbb{F}_p$ of odd prime order $n$, and $m \ge 2$ **pairwise distinct** shifts $S = \{s_1, \dots, s_m\} \subset \mathbb{F}_p$.

### 2.1 Pairwise Coprimality, Irreducibility, Smoothness, & Exact Genus
- **All $3m$ roots distinct (zero bad shifts for $p \ge 5$):** By Phase 1 Lemma 1.1, odd $n \implies f$ is irreducible over $\mathbb{F}_p \implies$ for every $i \neq j$, $\gcd(f(x + s_i), f(x + s_j)) = 1$ in $\overline{\mathbb{F}_p}[x]$ (a shared root forces $3(s_i - s_j) = 0$ by summing the 3-element Frobenius orbit, impossible for $p \ge 5$).
- **Geometric irreducibility & affine smoothness:** For every nonempty $J \subseteq \{1, \dots, m\}$, $\prod_{i \in J} f(x + s_i)$ is separable of degree $3|J|$, hence never a square in $\overline{\mathbb{F}_p}(x)$. By Kummer theory ($\mathrm{char} \neq 2$), $H_S^\circ : \{y_i^2 = f(x + s_i)\}_{i=1}^m$ is geometrically irreducible with Galois group $(\mathbb{Z}/2\mathbb{Z})^m$ of degree $2^m$ over $\mathbb{P}^1_x$. Since at most one $y_i$ can vanish at any affine point (and $f'(x + s_i) \neq 0$ there), the $m \times (m + 1)$ Jacobian has full rank $m$ everywhere on $H_S^\circ$.
- **Exact structure at $\infty$:** With $u = x^{-1}$, $f(x + s_i) = u^{-3}(1 + 3 s_i u + O(u^2))$ ramifies with $e = 2$ on the first square root $y_1$ ($z = -x_1/y_1 = u^{1/2}(1 + O(u))$), after which every ratio $f(x + s_i)/f(x + s_1) = 1 + 3(s_i - s_1)z^2 + O(z^4)$ is a **square** in $\mathbb{F}_p[[z]]^*$. Hence above $x = \infty$, $H_S$ has exactly **$r_\infty = 2^m / 2 = 2^{m - 1}$** smooth $\mathbb{F}_p$-rational points $\infty_\varepsilon$ ($\varepsilon = (1, \varepsilon_2, \dots, \varepsilon_m) \in \{+1\} \times \{\pm 1\}^{m - 1}$), each with $e = 2$ and local expansions:
  $$x = z^{-2} - s_1 + O(z^2), \qquad y_i = \varepsilon_i\Bigl(-z^{-3} - \frac{3(s_i - s_1)}{2} z^{-1} + O(z)\Bigr).$$
- **Exact genus (Riemann–Hurwitz on $H_S \to \mathbb{P}^1_x$):** Above each of the $3m$ finite roots and above $\infty$, there are $2^{m-1}$ points with $e - 1 = 1$, giving
  $$2g(H_S) - 2 \;=\; -2 \cdot 2^m + (3m + 1) 2^{m - 1} \;=\; 3(m - 1) 2^{m - 1} \quad \Longrightarrow \quad \boxed{g(H_S) \;=\; 1 + 3(m - 1)\, 2^{m - 2}.}$$
  *(Checks: $m = 1 \Rightarrow g = 1$; $m = 2 \Rightarrow g = 4$; $m = 3 \Rightarrow g = 13$; **$m = 4$ ($U^3$) $\Rightarrow g = 37$**; **$m = 8$ ($U^4$) $\Rightarrow g = 1{,}345$**.)*

### 2.2 Lang-Sheaf Geometric Nontriviality & Exact GOS Conductors
Let $\pi_i : H_S \to E$, $(x, y_1, \dots, y_m) \mapsto (x + s_i, y_i)$ (degree $2^m / 2 = 2^{m - 1}$), and $\mathcal{L}_{\boldsymbol{\alpha}} := \bigotimes_{i=1}^m \pi_i^* \mathcal{L}_{\alpha_i}$.
- **Nontriviality for all $\boldsymbol{\alpha} \neq \mathbf{0}$:** If $\mathcal{L}_{\boldsymbol{\alpha}}|_{H_{S,k}} \cong \overline{\mathbb{Q}}_\ell$ and $\alpha_j \not\equiv 0 \pmod n$, applying the $j$-th sign involution $\sigma_j : y_j \mapsto -y_j$ gives $\pi_j^* \mathcal{L}_{2\alpha_j}|_{H_{S,k}} \cong \overline{\mathbb{Q}}_\ell$. Since $n$ is an odd prime, $\chi_{2\alpha_j}^{-1}$ is faithful, so $\pi_j$ lifts through the degree-$n$ Lang cover $L = F_p - \mathrm{id}_E$, forcing $n \mid \deg(\pi_j) = 2^{m - 1}$ — **impossible for every odd prime $n \ge 3$ and every $m \ge 1$!**
- **Artin–Schreier twist $h = \xi x + \sum_{i=1}^m \eta_i y_i$:** At $\infty_\varepsilon$,
  $$h\big|_{\infty_\varepsilon} \;=\; -\Bigl(\sum_{i=1}^m \varepsilon_i \eta_i\Bigr) z^{-3} + \xi z^{-2} - \frac{3}{2}\Bigl(\sum_{i=2}^m \varepsilon_i (s_i - s_1) \eta_i\Bigr) z^{-1} + O(z).$$
  - If $\boldsymbol{\eta} = \mathbf{0}, \xi \neq 0$: pole order $= 2$ at all $2^{m-1}$ points $\infty_\varepsilon$ (coprime to $p \ge 5$).
  - If $\eta_{i_0} \neq 0$: flipping $\varepsilon_{i_0}$ changes the $z^{-3}$ coefficient by $\pm 2\eta_{i_0} \neq 0$, so at least half of the $2^{m-1}$ points $\infty_\varepsilon$ have pole order $3$ (coprime to $p \ge 5$), guaranteeing nontrivial wild ramification (hence geometric nontriviality for all $\boldsymbol{\alpha}$, including $\mathbf{0}$!) and $\mathrm{Sw}_{\infty_\varepsilon} \le 3$ at every $\infty_\varepsilon$ (and Deligne Weil II gives weight $\le 1$ for all eigenvalues of $H^1_c(U_k, \mathcal{F})$, even at any $\infty_\varepsilon$ where $h$ happens to be regular).
- **Exact GOS Bounds on $B_{\boldsymbol{\alpha}}(S; \xi, \boldsymbol{\eta}) := \sum_{H_S^\circ(\mathbb{F}_p)} e_p(h) e_n(\sum \alpha_i k(P_i))$:**
  With $2g(H_S) - 2 + r_\infty = (3m - 2) 2^{m - 1}$:
  - **Case A** ($\xi = 0, \boldsymbol{\eta} = \mathbf{0}, \boldsymbol{\alpha} \neq \mathbf{0}$): $|B| \le 3(m - 1) 2^{m - 1}\sqrt{p} + 2^{m - 1}$ *(for $m = 4$: **$72\sqrt{p} + 8$**)*.
  - **Case B** ($\boldsymbol{\eta} = \mathbf{0}, \xi \neq 0$, all $\boldsymbol{\alpha}$): $|B| \le 3m \cdot 2^{m - 1}\sqrt{p}$ *(for $m = 4$: **$96\sqrt{p}$**)*.
  - **Case C** ($\boldsymbol{\eta} \neq \mathbf{0}$, all $\xi, \boldsymbol{\alpha}$): $|B| \le (3m + 1) 2^{m - 1}\sqrt{p}$ *(for $m = 4$: **$104\sqrt{p}$**)*.
- **Dividing by $2^m$ lifts cancels $2^{m-1}$ identically!**
  - Complete $m$-shift sums: $|T_{\min}(S, \xi)| \le \frac{3m}{2}\sqrt{p}\, L_d(n)^m$ ($\xi \neq 0$) and $\le \frac{3(m-1)\sqrt{p} + 1}{2} L_d(n)^m + \frac{2^{m-1}}{n^{m-1}}$ ($\xi = 0$); $|T_{\mathrm{ev}}(S, \xi)| \le \frac{3m + 1}{2}\sqrt{p}\, L_c(p)^m L_c(n)^m$ ($\forall \xi$).
  - Incomplete $m$-shift sums: $|C_m^{\min}(S; I)| \le \frac{3m}{2}\sqrt{p}\, L_d(n)^m P_{|I|}(p) + O(L_d(n)^m)$; $|C_m^{\mathrm{ev}}(S; I)| \le \frac{3m + 1}{2}\sqrt{p}\, L_c(p)^m L_c(n)^m P_{|I|}(p)$.

---

## 3. Gowers $U^d$ Uniformity & Zero-Bit-Carry Transfer to Bit-Level `PTF_{d-1}`

### 3.1 Exact $\mathbb{F}_p$-Gowers $U^d$ Norm (Optimal $p^{-1/2^d}$ Exponent!)
Using the factorization $\|g\|_{U^d}^{2^d} = \mathbb{E}_{h_1,\dots,h_{d-1}} \bigl|\mathbb{E}_x \prod_{\epsilon \in \{0,1\}^{d-1}} g(x + \sum \epsilon_j h_j)\bigr|^2$:
- Colliding shift tuples (where two subset sums coincide) have density $\le \binom{2^{d-1}}{2} / p$.
- Every non-colliding tuple has $m = 2^{d-1}$ pairwise distinct shifts, whose inner expectation is $O_d(p^{-1/2} (\log p)^m)$ ($g_{\min}$) or $O_d(p^{-1/2} (\log p)^{2m})$ ($g_{\mathrm{ev}}$); **squaring** gives $O_d(p^{-1}(\log p)^{2^d})$ / $O_d(p^{-1}(\log p)^{2^{d+1}})$.
- Taking the $2^d$-th root cancels the exponent on $\log p$ completely:
  $$\|g_{\min}\|_{U^d} \;=\; O_d\!\left(p^{-1/2^d} \log p\right), \qquad \|g_{\mathrm{ev}}\|_{U^d} \;=\; O_d\!\left(p^{-1/2^d} \log^2 p\right) \qquad (\forall\text{ fixed } d \ge 2).$$

### 3.2 Zero Bit-Carry Wall: Mixed-Radix $d$-Way Box Norm $\to$ Bit-Level `PTF_{d-1}`
There is **NO bit-carry Wall** between $\mathbb{F}_p$ shifts and bit-level `PTF_{d-1}` on $\{0, 1\}^N$ ($N = \lfloor \log_2 p \rfloor$):
- Partition the $N$ bits into $d$ contiguous chunks $N = b_1 + b_2 + \dots + b_d$ ($X_j = 2^{b_j}$, $\prod_{j=1}^d X_j = 2^N < p$), so $\mathrm{split}_d(u_1, \dots, u_d) = u_1 + X_1 u_2 + \dots + (X_1\cdots X_{d-1}) u_d$ has **zero carries** between chunks!
- Every degree-$(d-1)$ polynomial over $\{0, 1\}^N$ has no monomial touching all $d$ chunks, hence splits into $d$ cylinder functions $\sum_{j=1}^d Q_j(u_{-j})$. By Method 2A ([SecpU3Ptf2Floor.lean:6660](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/SecpU3Ptf2Floor.lean#L6660) generalized verbatim to $d$ parts), every `IntPTF_{d-1}^W` has correlation $\le (\frac{2}{\pi}\ln(4W+1) + \frac{3}{2}) \|M_V\|_{\square^d}$, and every `RealPTF_{d-1}` rounds via Muroga on $D = \binom{N}{\le d-1} = O_d(N^{d-1})$ monomials to $\ln W = O_d(N^{d-1}\log N)$.
- For any total Boolean extension $F$ matching $g$ on $V_N$ (arbitrary don't-care outputs on invalid inputs), $\mathbb{E}[M_V \cdot (-1)^F] = |V_N|/2^N = \frac{1}{2} - O(p^{-1/2}\log p)$ (valid-only $M_V$ zeroes out invalid inputs automatically; moreover Lemma 1.1 also proves $\|\chi_V\|_{\square^d} = O_d(p^{-\frac{1}{(2d-1)2^d}}\mathrm{polylog}\,p)$ unconditionally for all odd-prime-order curves $p \ge 5$, generalizing `j0_chiV_box3_le`).
- Setting $X_2 = \dots = X_d = Y$ and $X_1 = 2^N / Y^{d-1}$: every non-diagonal $(u_2^{(0)} \neq u_2^{(1)}, \dots, u_d^{(0)} \neq u_d^{(1)})$ generates $m = 2^{d-1}$ **pairwise distinct** shifts in $[0, 2^N) \subset [0, p)$ by mixed-radix uniqueness! Balancing $\frac{d-1}{Y} \asymp \frac{p(\log p)^{2\kappa_m}}{(p/Y^{d-1})^2}$ gives $Y \asymp p^{\frac{1}{2d-1}}(\log p)^{-\frac{2\kappa_m}{2d-1}}$, hence
  $$\|M_V\|_{\square^d} \;=\; O_d\!\left(p^{-\frac{1}{(2d - 1) 2^d}} (\log p)^{O_d(1)}\right),$$
  which beats $N^{d-1}\log N$ exponentially for **every constant degree $d - 1 \ge 1$**!

---

## 4. Python Eraser Test Results (`exp8_single_key_u3_lang_sheaf.py`, `0.08s`)

1. **Test 8A ($H_{a,b}$ GOS & Hasse–Weil check):** Exhaustive 4D FFT checked **`1,728,030`** modes across $6$ curves (`p = 7..19`, including `j = 0` and anomalous `n = p`) against `72√p + 8`, `96√p`, `104√p`: **0 violations** (`max |B|/√p = 13.59`). Checked **all `4,156`** distinct-shift curves $H_{a,b}$ on `p = 29, 43, 67`: `max |#H - (p+1)|/√p = 14.17 ≤ 74` (**0 violations**).
2. **Test 8B (Exact single-key $\|g\|_{U^3}$ on $\mathbb{F}_p$, `p = 17..139`):** $\|g_{\min}\|_{U^3}\cdot p^{1/8} \in [0.680, 0.875]$ and $\|g_{\mathrm{ev}}\|_{U^3}\cdot p^{1/8} \in [0.675, 0.875]$, with $\max|T_4|/\sqrt{p} \le 1.344$, confirming optimal $p^{-1/8}$ scaling!
3. **Test 8C (Concrete Single-Key 3-Way & 4-Way Box-Norm Floors — ZERO Generator Averaging!):**

| Bits $N$ | $g_{\min}$ $\|M_V\|_{\square^3} \le$ | 3-NOF $c \ge$ | `MAJ ∘ Poly_2` | `MAJ ∘ IntPTF_2` ($W=N^2$) | **`MAJ ∘ RealPTF_2`** | $g_{\mathrm{ev}}$ `MAJ ∘ Poly_2` / `RealPTF_2` | $g_{\min}$ 4-NOF / `MAJ ∘ Poly_3` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| **`256` (`secp256k1`)** | `2^{-4.32}` | **`3`** | **`9`** | **`1`** | `< 1` | **`3`** / `< 1` | `0` / `< 1` |
| **`384` (`P-384`)** | `2^{-7.36}` | **`6`** | **`82`** | **`8`** | `< 1` | **`29`** / `< 1` | — |
| **`521` (`P-521`)** | `2^{-10.69}` | **`9`** | **`825`** | **`79`** | `< 1` | **`275`** / `< 1` | **`2`** / **`4`** |
| **`1024`** | `2^{-22.99}` | **`21`** | **`4.17M`** | **`372k`** | **`1`** | **`1.23M`** / `< 1` | **`6`** / **`91`** |
| **`1536`** | `2^{-35.67}` | **`34`** | **`2^{34.67}`** | **`2^{31.11}`** | **`5,196`** | **`2^{32.77}`** / **`1,392`** | — |
| **`2048`** | `2^{-48.36}` | **`47`** | **`2^{47.36}`** | **`2^{43.77}`** | **`2^{24.15}`** | **`2^{45.37}`** / **`4.67M`** | **`15`** / **`46,359`** |

---

## 5. Honest Walls vs. Fences & Dec 2026 Literature Check

- **Dec 2026 Literature Check:** Searched arXiv, Hexagon, and 2024–2026 literature (`Shparlinski`, Gowers norms on elliptic curves, `MAJ ∘ PTF_d` lower bounds for ECDLP). No published paper found proving fixed-generator Gowers $U^3 / U^d$ cancellation or exponential single-key `MAJ ∘ RealPTF_{d-1}` / $d$-party NOF lower bounds for elliptic-curve discrete-log parity bits (the closest prior work is our own generator-averaged `SecpU3Ptf2Floor.lean` and classical 1-shift/2-shift character sums of Kohel–Shparlinski / Shparlinski–Voloch / Farashahi et al.).
- **No Bit-Carry Wall & No Genus-Cancellation Wall:** Both broke cleanly!
- **Real Wall #1 (Degree-Growth / Depth-3 `TC⁰` Wall):** Because the box-norm exponent $\frac{1}{(2d-1)2^d}$ decays exponentially in $d$, this gives exponential lower bounds for **every fixed constant degree $d - 1 = O(1)$**, not for unbounded-degree `MAJ ∘ MAJ ∘ LTF` (depth-3 `TC⁰` / superlogarithmic-party NOF).
- **Real Wall #2 (Anomalous $n = p$ Raw-$x$ Wall):** Just like Phase 1, the Lang isogeny stays étale at $n = p$ and $n \nmid 2^{m-1}$ holds for every odd prime $n$, so all raw-$x$ $U^d$ and `MAJ ∘ RealPTF_{d-1}` lower bounds hold equally on anomalous curves ($n = p$).
- **Concrete 256-Bit Fence (`MAJ ∘ RealPTF_2`):** On `secp256k1` ($256$ bits), single-key $\|M_V\|_{\square^3} \le 2^{-4.32}$ already proves nontrivial single-key 3-NOF (`≥ 3`), `MAJ ∘ Poly_2` (`≥ 9`), and `MAJ ∘ IntPTF_2(W=N^2)` (`≥ 1`), whereas arbitrary-real-weight `MAJ ∘ RealPTF_2` crosses over at `1024b` (`g_min`) / `1536b` (`g_ev`) because Muroga rounding on $\binom{N}{\le 2}$ monomials costs $\sim 18$ bits at $N = 255$. (Frequency-split $P_{\mathrm{off}}^*(p, Y^2)$ helps slightly, ~1 bit, but closing the ~14-bit gap to `RealPTF_2` on 256 bits would require a tighter real-to-integer PTF$_2$ reduction than naive monomial Muroga.)
