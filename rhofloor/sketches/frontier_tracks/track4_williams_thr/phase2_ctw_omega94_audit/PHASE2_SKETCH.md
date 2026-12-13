# Track 4 Phase 2 Sketch — Does Late-2026 $\omega = 9/4, \alpha = 1/2$ Push `THR ∘ THR` Past $n^{2.5}$? Plus Distinct-Vector Jitter & John-Ellipsoid MVEE Probe

**Scope & Hygiene Note:** All Phase 2 work lives strictly inside [phase2_ctw_omega94_audit/](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/phase2_ctw_omega94_audit/). None of the Sign-Off #3 files (`PROOF_DRAFT.md`, `MORNING_BRIEF.md`, `eraser7_verified_mub_barriers.py`) were modified. Every theorem and exponent below was audited directly from primary PDFs (`ECCC TR26-039`, `ECCC TR16-100`, `arXiv:1608.04355`, `arXiv:1401.2444`, `rectangularmultopt.pdf`, and arXiv abstracts `2610.10494`, `2610.30054`, `2610.28627`, `2612.07975`).

---

## 1. Primary Audit: Why $\omega = 9/4, \alpha = 1/2$ Gives **ZERO** Exponent Gain on Chen–Tal–Wang (`TR26-039`) — Exact Wall Breakdown

### 1.1 Exact Three-Way Wall Fixing Chen–Tal–Wang (STOC 2026) at $n^{2.5 - \varepsilon}$
Reading **Lijie Chen, Avishay Tal, and Yichuan Wang**, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits* (ECCC TR26-039, March 2026; STOC 2026) end-to-end proves conclusively that their $n^{2.5 - \varepsilon}$ `CAPP` / $\mathsf{E}^{\mathsf{NP}}$ exponent is **100% independent of $\omega$ and $\alpha$**. Even $\omega = 2, \alpha = 1$ would not move $2.5$ to $2.5001$:

1. **Wall 1 — Random Restriction Shrinkage (CTW Lemma 4.1 / Appendix A.3, Kane–Williams STOC 2016):**
   Picking a partition $I \in \binom{[n]}{k}$ with $k = n^{\varepsilon/10}$ alive variables, each bottom `THR` gate remains non-constant on $\mathrm{Column}_z^{(I)}$ with probability $\le O(k / \sqrt{n}) = O(n^{-1/2 + \varepsilon/10})$ (proved via elementary Sperner/chain double-counting for all unate functions, tight for `MAJ_n`). Starting from $m = n^{\beta}$ bottom `THR` gates, a $1 - n^{-\varepsilon/3}$ fraction of columns $z$ retain at most
   $$\ell = n^{\beta - 1/2 + O(\varepsilon)}$$
   non-constant bottom gates. **(Zero dependence on $\omega, \alpha$.)**
2. **Wall 2 — Subcube List-Approximating Polynomial Degree (CTW Lemma 5.1 / Alman–Williams FOCS 2015):**
   On any subcube $X \subseteq \{0, 1\}^m$ of dimension $\ell$, CTW's $2\log n$-layer recursive halving with quasipolynomial advice $a(X, r) \in [n^{10\log n}]$ produces $\mathbb{F}_2$-polynomials $P_{r, a}$ for `1hotSUM` of degree
   $$d_{\mathrm{poly}} = \widetilde{O}(\sqrt{\ell}) = \widetilde{O}\!\left(n^{\frac{\beta - 1/2}{2} + O(\varepsilon)}\right).$$
   The $\sqrt{\ell}$ exponent matches the Razborov–Smolensky lower bound $\Omega(\sqrt{\ell})$ for probabilistic $\mathbb{F}_2$-polynomials of `MAJ_ℓ`. **(Zero dependence on $\omega, \alpha$.)**
3. **Wall 3 — Monomial Explosion vs. Williams's $2^{c_W n}$ Truth-Table Lemma (CTW Lemma 5.3 / Appendix A.4 & Lemma 3.10):**
   Expanding `POLYF2[d_poly] ∘ ETHR` into `1hotSUM ∘ ETHR` yields $\binom{m}{d_{\mathrm{poly}}} = 2^{\Theta(d_{\mathrm{poly}} \log n)}$ gates. Requiring $\binom{m}{d_{\mathrm{poly}}} \le 2^{c_W n}$ forces
   $$d_{\mathrm{poly}} = o\!\left(\frac{n}{\log n}\right) \;\Longleftrightarrow\; \ell = o\!\left(\frac{n^2}{\log^2 n}\right) \;\Longleftrightarrow\; \beta - \frac{1}{2} < 2 \;\Longleftrightarrow\; \mathbf{\beta < 2.5}.$$
   **Where rectangular MM ($\alpha$) actually enters CTW26:** *solely* inside the constant $c_W$ (`1/100` in CTW Lemma 3.10, citing Williams STOC 2014)! Upgrading $\alpha$ from $0.172 \to 0.3213 \to 1/2$ only changes a multiplicative constant $c_W \in (0, 1)$, whereas for $\beta = 2.5 + \delta$, $\binom{m}{d_{\mathrm{poly}}} = 2^{\Theta(n^{1+\delta/2}\log n)} \gg 2^n$ blows past $2^n$ super-exponentially.

### 1.2 Why Swapping in ACW16's $\ell^{1/3}$ Probabilistic PTF Does NOT Beat $n^{2.5}$ Deterministically
A tempting Fence-breaking attack is to keep CTW's random restriction ($\ell = n^{\beta - 1/2}$) and subcube advice, and replace $\sqrt{\ell}$-degree $\mathbb{F}_2$-polynomials with Alman–Chan–Williams's (FOCS 2016, Thm 1.3) $\ell^{1/3}$-degree **probabilistic PTF** (which at $\ell^{1/3} < n/\log n$ would formally suggest $\beta < 3.5$ for `MAJ ∘ THR`!). Auditing this exposes an exact **deterministic seed-length Wall**:
- For **CAPP**, PTFs output real/integer values (huge when $1$, in $[-1, 1]$ when $0$), so averaging over $y \in \{0, 1\}^I$ destroys exact $\{0, 1\}$ counts.
- For **deterministic `Gap-UNSAT`**, checking $\bigvee_{y \in \{0, 1\}^I} C(y, z)$ via a sum of PTFs over $y \in \{0, 1\}^I$ fails catastrophically if **even a single** $y$ errors (discrete Chebyshev explodes outside $[0, t']$). Preventing any bad $y$ requires per-input error $< 2^{-|I|}$, which under $k$-wise independence or Nisan's PRG requires seed length $\Omega(|I| \log m) \gg |I|$, wiping out the $2^{n - |I|}$ savings when enumerating seeds deterministically! (And randomized `Gap-UNSAT` is trivial in $O(1)$ random samples; meanwhile deterministic PTFs for `OR_s ∘ MAJ_ℓ` revert to degree $\Theta(\sqrt{\ell \log(s\ell)})$, returning to $\beta = 2.5$.)

### 1.3 Complete Audit Table: Which Published Bounds Move Under Late-2026 $\omega = 9/4, \alpha = 1/2$?

Recall the late-2026 rectangular matrix multiplication state of the art:
- **Exact $N^2 \mathrm{polylog}\,N$ / $\Theta(N^2)$ regime:** Still capped at Coppersmith's $\alpha_0 = 2/(5\log_2 5) \approx 0.17227$; Lee (`arXiv:2612.07975`, Dec 4, 2026) removes Coppersmith's $\log^2 N$ to $\Theta_\alpha(N^2)$ for $\alpha < \alpha_0$, without increasing $\alpha_0$.
- **$N^{2+o(1)}$ regime (tight over every field):** Uznański (`arXiv:2610.10494v2`), Amanov–van den Berg–Zuiddam (`arXiv:2610.30054`), and Vassilevska Williams (`rectangularmultopt.pdf`, matching lower bound) establish $\omega(1, k, 1) = 2$ for $0 \le k \le 1/2$ ($\alpha = 1/2$) and $\omega(1, k, 1) = 1 + k + \frac{1}{4k}$ for $k \ge 1/2$.

| Published Result | Circuit / Problem | Does $\omega = 9/4, \alpha = 1/2$ improve the exponent? | Exact Quantitative Effect & Bottleneck |
|---|---|---|---|
| **Chen–Tal–Wang (STOC 2026, TR26-039)** | `⊕₂ ∘ THR ∘ THR` CAPP ($n^{2.5-\varepsilon}$) | **NO (Wall)** | $\alpha$ only sits inside $c_W$ of Lemma 3.10; $2.5$ is locked by $n^{-1/2}$ restriction + $\sqrt{\ell}$ degree. |
| **Tamaki (2016, TR16-100)** | `THR ∘ THR` `#SAT` ($n^{2-\varepsilon}$) | **NO (Wall)** | Locked by $\widetilde{O}(\sqrt{m})$ probabilistic polynomial degree vs. $n/\log n$. |
| **Alman–Chan–Williams (FOCS 2016, Thm 1.8)** | `ACC⁰ ∘ LTF ∘ LTF` deterministic SAT ($n^{2-\delta}$) | **NO (Wall)** | Locked by $\widetilde{O}(\sqrt{n^{2-\delta}})$ degree in Steps 3 & 5. |
| **Alman–Chan–Williams (FOCS 2016, Thm 1.9)** | `MAJ ∘ AC⁰ ∘ LTF ∘ AC⁰ ∘ LTF` rand. SAT ($n^{6/5-\varepsilon}$) | **NO (Wall)** | Locked by degree product $n^{3/5} \cdot n^{2/5} = n^1$. |
| **Williams (STOC 2014, Thms 1.5 & 3.1)** | Batch eval of exp-weight `THR ∘ THR` on all $2^n$ inputs ($S = N^\delta = 2^{(\delta/2)n}$) | **YES (in $2^{n+o(n)}$ time!), NO lower-bound transfer** | Balancing $N^{2+2\delta-k}$ vs. $N^{\omega(1,k,1)}$: for $\delta \le \alpha/2 = 1/4$ ($S \le \mathbf{2^{n/8}}$, up from $2^{n/24}$ in $2^n\mathrm{poly}(n)$ via $\alpha_0=0.1723$ and $2^{0.0803n}$ via $\alpha=0.3213$), runs in $2^{n+o(n)}$ time; for $\delta > 1/4$, runs in $N^{E(\delta)+o(1)}$ with $E(\delta) = \frac{7+6\delta-\sqrt{4\delta^2+4\delta-1}}{4} < 2+\delta$ (at $S = 2^{n/2}$: $2^{1.2943n}$ vs. $2^{1.5n}$). **Blocked from `NEXP ⊄ THR ∘ THR`** by lack of outer OR/SUM closure and $N^{2+\eta}$ slack killing $2^{n-n^\varepsilon}$ savings. |
| **Williams (STOC 2005)** | Exact MAX-2-SAT (`THR ∘ AND₂`) | **YES** | $O(2^{\omega n/3}) \implies 2^{(3/4+\gamma)n}$ (down from $2^{0.7905n}$) via constructive Pass (`2610.28627`) / Shpilka (`TR26-281`). |
| **ACW (FOCS 2016, Thms 1.4–1.5)** | Offline Nearest Neighbors | **Constant in exponent only** | Inner-dim slack $0.1 \to < 0.5$ improves constant inside $O(\cdot)$, not $c^{-1/3}\log^{-3/2}c$ scaling. |

No Nov–Dec 2026 paper was found improving `THR ∘ THR` or `TC⁰` CAPP/`#SAT` exponents via $\omega = 9/4, \alpha = 1/2$ — and the audit above explains *why*.

---

## 2. Secondary Probe: Distinct-Vector Jitter vs. John-Ellipsoid (MVEE) Camera (`eraser8_distinct_jitter_john.py`)

We tested both questions from Astra's multiplicity caveat on Theorem 1's `q=8, R=67, N=9,348` (`54.6726%` negative) cloud in [eraser8_distinct_jitter_john.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/phase2_ctw_omega94_audit/eraser8_distinct_jitter_john.py) (single-threaded, `50.03s`):

### 2.1 Result 8A — Distinctness Is Only a **FENCE** for SVD / Tilt / Mean / MWU
Adding zero-mean spherical jitter (`sigma = 1e-6` or `1e-4`) makes **all `9,348` vectors strictly pairwise distinct** (deduplication removes **0** vectors!), while preserving every open strict inequality of Theorem 1:
- `sigma = 1e-4`: `min_dist(guilty copies) = 8.90e-05 > 0`, `min_safe = +0.005682`, `min_gap = 0.000883`, **`SVD_hits = 0/268`, `Tilt_hits = 0`, `MWU(25) = 0/50`**!
- (At `sigma = 1e-3`, jitter exceeds the `0.0023` eigenvalue gap and rotates SVD axes, leaking `25/268` hits.)

### 2.2 Result 8B — **HUGE SURPRISE:** John-Ellipsoid (Khachiyan MVEE) Contact Points **CRUSH** Theorem 1's `54.67%` Cloud (`134/134`!)
Running Khachiyan's $O(N \cdot \mathrm{poly}(R))$ Minimum-Volume Enclosing Ellipsoid (both origin-centered and general affine) on BOTH the unjittered (`sigma = 0`) and strictly distinct (`sigma = 1e-4`) Theorem 1 clouds:
- **Origin-MVEE (`sigma = 0` & `1e-4`):** **`134 / 134`** of the top-`2R` contact points by Mahalanobis leverage $g_i = q_i^\top X^{-1} q_i$ are **GUILTY** (`128 / 134` by dual weight $u_i$; **`93.88%`** of total MVEE dual mass lands on guilty vectors!).
- **Affine-MVEE (`sigma = 0` & `1e-4`):** **`134 / 134`** by leverage $g_i$ are **GUILTY** (`128 / 134` by dual weight $u_i$; **`92.92%`** of total dual mass lands on guilty vectors!).

### 2.3 Exact Geometric Reason (Why SVD Missed What MVEE Caught!)
- In Theorem 1, **guilty–guilty negativity** forces $\frac{c_g}{r_g} < \frac{1}{\sqrt{q+1}}$, while **safe–guilty positivity** on any coordinate axis forces $\frac{c_s}{r_s}\cdot\frac{c_g}{r_g} > \frac{1}{\sqrt{q^2-1}} = \frac{1}{\sqrt{q-1}\sqrt{q+1}}$.
- Dividing immediately gives $\frac{c_s}{r_s} > \frac{1}{\sqrt{q-1}} > \frac{1}{\sqrt{q+1}} > \frac{c_g}{r_g}$, hence **$r_s < r_g$ unconditionally** (and antipodal safe–safe positivity further caps $r_s < 1/\sqrt{2} \ll r_g \to 1$)!
- Axis-aligned linear cameras (`SVD`, `Tilt`) miss the guilty MUB vectors ONLY because each guilty coordinate has tiny magnitude $1/\sqrt{d-1}$ — the safe cross-polytope spikes along the axes while the guilty MUB vectors bulge far outside $\operatorname{conv}(U_{\mathrm{safe}})$ (and outside the radius-$r_s$ horizontal $\ell_2$-ball) along diagonal directions.
- The **John Ellipsoid (MVEE)** is rotationally invariant ($\ell_2$-aware, not axis-aligned), so it stretches directly onto the outer radius-$r_g$ guilty shell and grabs guilty contact points immediately in $O(N \cdot \mathrm{poly}(R))$ time!

**Next Sharp Question (Round 3 Frontier):** Can an adversary build *any* $> 50\%$-negative cloud in $\mathbb{S}^{R-1}$ whose guilty points sit strictly inside the John Ellipsoid of its safe points, or does MVEE contact-point probing break the MUB barrier generally?
