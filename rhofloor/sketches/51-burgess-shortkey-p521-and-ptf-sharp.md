# Sketch 51 — Wave 37A: `CubefreeBurgess` + `EllipticCoverage` (`b/2 → b/4` Attack on `secp256k1` & NIST `P-521`), Sharp `3.191539 d √n` PTF Sensitivity, & Family 112 Audit

> **Status:** Complete & Lean 4.36 verified (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `117/117` public theorems strictly within `[propext, Classical.choice, Quot.sound]`, `106/106` zero-float exact witness checks passing 100%).
> **Primary Lean artifact:** [ShortIntervalBurgessAndPtfSharpFloor.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/RhoFloor/ShortIntervalBurgessAndPtfSharpFloor.lean)
> **Full verbatim telemetry & Lean audit:** [burgess-shortkey-p521-results.md](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/sketches/burgess-shortkey-p521-results.md)
> **Reproducible scripts & exact zero-float verifier:** [run_w37a_experiments.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/sketches/colab-burgess-shortkey-p521/run_w37a_experiments.py), [verify_exact_witnesses.py](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/sketches/colab-burgess-shortkey-p521/verify_exact_witnesses.py), [results.json](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/sketches/colab-burgess-shortkey-p521/results.json) (24 KB)

---

## 0. Executive Verdict Matrix (Brutally Honest — Falsify-First)

| Leap / Hypothesis | Verdict | Exact Technical Finding | Smart $n = p$ Loophole? |
|---|---|---|---|
| **1A-i:** `CubefreeBurgess` (`sulmone/ai-research`) breaks `b/2 → b/4` (`k > 128 → 65` on `secp256k1`, `261 → 131` on `P-521`) on single-prime `isValidSecpX` / `isValidP521X` | **NO (Double Obstruction)** | (1) **Universal 2-Torsion Obstruction:** Every odd-order short Weierstrass curve (`secp256k1`, all 5 `secp384k1`, NIST `P-256`/`P-384`/`P-521`) has **0 roots in $\mathbb{F}_p$** and an **irreducible** defining cubic over $\mathbb{F}_p$. On `secp256k1`, $(-7)^{(p-1)/3} \equiv \beta \ne 1 \pmod p$ (Bitcoin's GLV cube root of unity!). Thus $\chi_p(f(x)) = \chi_{\mathbb{F}_{p^3}}(x - \alpha)$ needs 3D boxes $> p^{3/4+3\varepsilon}$, not 1D intervals $< p^{1/2}$. (2) **Gram Degree-2/6 Barrier:** Even for linear $\chi_p(x+c)$, off-diagonal Gram pair sums $\sum_{u<H} \chi_p((u+c_1)(u+c_2))$ are degree $2$ (degree $6$ for curves), where Burgess's $u \mapsto u+ab$ amplification fails below $p^{1/2}$. | **N/A** (barrier is provability, not truth: empirical 1D/2D cancellation holds at $O(\sqrt{H})$ down to $H = p^{0.25}$). |
| **1A-ii:** `lsernau/grh-lean` (Dirichlet GRH + Pólya–Vinogradov) breaks fixed-prime `isValidSecpX` / `isValidP521X` below $p^{1/2}$ | **NO** | `grh/src/Lib/Analytic/PolyaVinogradov.lean` proves classical $\ll \sqrt{q}\log q$ (PV). Even full Dirichlet GRH over $\mathbb{Q}$ improves *multiplicative* character sums to $O(\sqrt{q}\log\log q)$ or short sums for primitive Dirichlet characters $\chi \pmod q$, NOT degree-3/6 polynomial curve sums $\sum_{x < H} \chi_p(f(x))$ over a fixed prime $p$ below $p^{1/2}$. | **N/A** |
| **1A-iii:** Where `CubefreeBurgess` **GENUINELY** smashes the $q^{1/2}$ PV wall (`b/2 → b/4`) | **YES (Linear / Multi-Prime Jacobi)** | For ANY matrix whose off-diagonal Gram sum is a **degree-1 primitive character modulo a cubefree modulus** — e.g. the **multi-prime Jacobi matrix** $M_{x,q} = (\frac{x}{q})$ ($q_1 q_2 \le Q^2$ squarefree $\Rightarrow H = Q^{1/2 + 2\delta}$ beats PV's $Q \log Q$ by $2\times$ in the exponent!) or 1D `LSB`-strip linear $\chi_p(x)$ (`k ≤ 191` on `secp256k1`, `k ≤ 390` on `P-521`) — `burgess_gram_opNorm_le` and `burgess_short_interval_floors` transfer directly to Forster / `UPP` / `THR_W ∘ RealLTF` at $H = q^{1/4+\delta}$. | **Fails Smart** (Jacobi/Legendre character sums are group-order blind). |
| **1A-iv:** `EllipticCoverage.Unconditional` additive energy $E_m(F)$ separates `secp256k1`/`P-521` from Smart anomalous $n = p$ curves | **NO (Group-Agnostic)** | `EllipticCoverage` averages over primes $p \in [P, 2P]$ (applying `CubefreeBurgess` in the *prime* variable $p$ via quadratic reciprocity) and explicitly disclaims single-prime guarantees. Our group-agnostic Cauchy–Schwarz theorem (`additiveEnergy_sumset_discrepancy_le`) and live test over $\mathbb{F}_{1009}$ (`y^2 = x^3 + x + 79`, $\#E = 1009 = p$ vs. `y^2 = x^3 + 7`, $\#E = 1029$) show $E_2(F_x)/|F_x|^2$ (`4.60` vs `3.62`), $E_2(F_{\text{key}})$ (`21856` identical!), and $E_2(X(F_{\text{key}}))/H^2$ (`2.75` vs `2.84`) do **NOT** separate ordinary curves from Smart $n = p$. | **FAILS SMART $n = p$** (explicitly confirmed algebraically & empirically). |
| **1A-v (Positive Discovery):** Single-Key NIST `P-521` (`secp521r1`, $p = 2^{521}-1$) Exponential Floors via Degree-6 Weil–PV | **YES (+33 bits over `secp256k1`!)** | On `(2^396, 2^124)` ($2^{520} < p_{521}$, $B_{\text{pair}} < 2^{271.59} < 2^{272}$): **$\mathrm{signRank} / \gamma^{-1} > 2^{61}$** ($> 2.3 \times 10^{18}$), **$\mathrm{UPP} \ge 62$**, **`THR_W / MAJ_s ∘ RealLTF` $> 2^{53}$** (elementary dyadic staircase; $> 2^{55}$ with trig staircase `55.78`), and completely unrestricted **`THR_s ∘ RealLTF` `s ≥ 31`** (dyadic) / **`s ≥ 32`** (trig) via Muroga (`31 \cdot 2^{49} < 2^{54} < 2^{55}` vs `17` on `secp256k1` and `25` on `secp384k1`). | **Fails Smart** (single-key Weil–PV curve membership holds identically on anomalous curves; honest curve-membership floor). |
| **1B (Breakthrough):** Sharp `8 / √(2π) < 476765550/149384251 ≈ 3.191538244 d √n` PTF Average Sensitivity & `(8/√π) d √η` Noise Sensitivity (`floration/bigOspeedrunning` + Lagdive–Aglave–Damre + Wallis) | **YES (`2.5066×` Sharpening + FIRST Single-Key Sensitivity PTF Floors!)** | Replaces `PTFSensitivityFloor.lean`'s `8 d √n` with `(8/√(2π)) d √n < (476765550/149384251) d √n` and `8√2 d √η` with `(8/√π) d √η`. Combining with exact low+high bit-flip Weil–PV pair sums yields the **first unconditional single-key sensitivity PTF degree floors without Farkas LPs**: **`secp256k1`: vacuous `0.898` $\to$ `deg ≥ 3`** (`I ≥ 115`); **`secp384k1`: `2 → 3`** (`I ≥ 178`; ideal `4`); **NIST `P-521`: `2 → 4`** (`I ≥ 247`)! Multi-point `Parity` / `m`-point `secp256k1` jumps: `256: 2 → 6`, `384: 3 → 7`, `521: 3 → 8`. | **Fails Smart** (sensitivity of curve membership / parity holds identically on Smart $n = p$). |
| **1C:** `openai/math` Family 112 ($2^{\omega(\sqrt{n})}$ Depth-3 Circuit LB in $\mathsf{P}$) transfers to `isValidSecpX` / `isValidP521X` / `ECDLP` or passes Smart $n = p$ | **NO (Width-Dimension Wall + In-$\mathsf{P}$ Barrier)** | Family 112 combines (1) Signed-CNF random restriction (already in `RhoFloor/Depth3SignedCNF.lean`), (2) Disjoint Sunflower Sparsification (IPZ + Dell–Husfeldt–Marx–Taslaman–Wahlén), and (3) a $\mathsf{P}$-computable parameter-indexed polynomial-of-linear-hash slice. At width $k = \Theta(\sqrt{n})$, surviving live subcubes have dimension $m = O(\sqrt{n})$ ($2^{O(\sqrt{n})} \ll p^{1/4} \ll p^{1/2}$ — far below both Burgess and Weil–PV), AND the hard language itself is in $\mathsf{P}$, so depth-3 OR–AND–OR bounds cannot separate `ECDLP` from Smart $n = p$. | **FAILS SMART $n = p$** (hard language is inside $\mathsf{P}$). |

---

## 1. Leap 1A — Forensic Audit of `CubefreeBurgess`, `EllipticCoverage`, `lsernau/grh-lean`, & NIST `P-521`

### 1.1 Universal 2-Torsion Cubic-Splitting Obstruction (Kernel-Verified in Lean 4.36)

Could a cryptographic elliptic curve's defining cubic $f(x) = x^3 + Ax + B$ split into linear factors over $\mathbb{F}_p$, allowing 1D linear `CubefreeBurgess` (`H = p^{1/4+\delta}`) to attack `isValidSecpX` or `isValidP521X`?

**Theorem (`shortWeierstrass_cubic_irreducible_of_odd_card`, `L364`):** Over any prime field $\mathbb{F}_p$ ($p \ge 5$), for any nonsingular short Weierstrass curve $E: y^2 = f(x) = x^3 + Ax + B$ ($4A^3 + 27B^2 \ne 0$):
1. The affine point count satisfies $\#E(\mathbb{F}_p) = 1 + \sum_{x \in \mathbb{F}_p} \#\{y : y^2 = f(x)\} \equiv 1 + \#\{x \in \mathbb{F}_p : f(x) = 0\} \pmod 2$ (`shortWeierstrassCard_mod_two`, `L312`).
2. A squarefree depressed cubic cannot have exactly $2$ roots in $\mathbb{F}_p$: if $r_1 \ne r_2$ are roots, Vieta forces a third root $r_3 = -(r_1 + r_2)$, and nonsingularity ($4A^3 + 27B^2 \ne 0$) guarantees $r_3 \notin \{r_1, r_2\}$ (`weierstrassCubic_third_root_distinct`, `L204`; `weierstrassCubic_roots_card_ne_two`, `L234`).
3. Consequently, **every prime-order (or odd-order) short Weierstrass curve has $0$ roots in $\mathbb{F}_p$ and an irreducible defining cubic over $\mathbb{F}_p$**.

Direct kernel-verified witnesses (strictly zero `native_decide`, computed via `RhoFloor.Primality.powModFuel` and Frobenius Bézout certificates):
- **Bitcoin `secp256k1` (`X^3 + 7` over $\mathbb{F}_{p_{256}}$):** $p \equiv 1 \pmod 3$, $p \equiv 3 \pmod 4$, and $(-7)^{(p-1)/3} \equiv \texttt{Secp256k1.beta} \ne 1 \pmod p$ (`secp256k1_neg7_cubic_char_eq_beta`, `L413`; `secp256k1_cubic_irreducible`, `L444`) — literally Bitcoin's GLV cube root of unity!
- **All five `secp384k1` candidates (`callebtc384k1`, `roasbeefMain384k1`, `roasbeefSmallC384k1`, `roasbeefTwistOptB11`, `roasbeefLeanCert384k1`):** All five satisfy $p \equiv 1 \pmod 3$ and $(-b)^{(p-1)/3} \not\equiv 1 \pmod p$ (`all_five_secp384k1_cubic_irreducible`, `L488`).
- **NIST `P-521` (`X^3 - 3X + b_{521}` over Mersenne $\mathbb{F}_{2^{521}-1}$):** Verified via an explicit 521-bit Frobenius Bézout inverse $U(X) \cdot (X^p - X) \equiv 1 \pmod{X^3 - 3X + b_{521}}$ (`P521.frob_xp_cert`, `L635`; `P521.frob_bezout_cert`, `L639`; `P521.cubic_irreducible`, `L680`) — kernel-checked in under 2 seconds!
- **Controls (`verify_exact_witnesses.py`):** `Curve25519` (cofactor $h = 8$) has $1$ root ($x = 0$), and $y^2 = x^3 - x$ over $\mathbb{F}_{p_{256}}$ (cofactor $h = 4$) has $3$ roots ($0, \pm 1$), confirming that cubic splitting happens **only** when $2 \mid \#E(\mathbb{F}_p)$.

### 1.2 Why `CubefreeBurgess` + Dirichlet GRH Do Not Break Single-Prime `b/2 → b/4` — and Where `CubefreeBurgess` *Does* Win

1. **Irreducible cubic obstruction:** Because $f(x) \in \mathbb{F}_p[x]$ is irreducible, $\chi_p(f(x)) = \chi_{\mathbb{F}_{p^3}}(x - \alpha)$ where $\alpha$ generates $\mathbb{F}_{p^3}/\mathbb{F}_p$. Extension-field Burgess (Davenport–Lewis 1963 / Chang 2008 / Gabdullin 2018) requires 3-dimensional boxes of volume $> p^{3/4 + 3\varepsilon}$ — it cannot touch a 1-dimensional interval $[0, H) \subset \mathbb{F}_p$ of length $H < p^{1/2}$.
2. **Gram pair-sum degree barrier:** Even for linear $\chi_p(x + c)$, the Forster/spectral Gram matrix off-diagonal entries are degree-2 sums $\sum_{u < H} \chi_p((u + c_1)(u + c_2))$ (degree 6 for elliptic curves). Burgess's $u \mapsto u + ab$ amplification breaks because $a^{-1}(c_2 - c_1)$ prevents 1D variable collapse below $p^{1/2}$ (a famous open problem in analytic number theory).
3. **Empirical reality vs. provability:** Our sliding-window and 2D spectral scans (`p = 1009, 4003, 16001, 65521, 100003`) confirm that **both** linear $\chi_p(x)$ and cubic $\chi_p(x^3 + 7)$ cancel at $O(\sqrt{H})$ all the way down to $H = p^{0.25}$ (e.g., at $p = 100003$, $\alpha = 0.25$, $H = 18$, $\max|\sum \chi(x^3+7)|/\sqrt{H} = 2.83$, vs. $3.77$ for linear; at $p = 65521$, $H = V = 16$, Forster $\sqrt{HV}/\|M\|_{\text{op}}$ is `2.277` cubic vs `2.233` linear). Thus the $b/2$ fence is a **provability barrier**, not a failure of pseudorandomness.
4. **Where `CubefreeBurgess` GENUINELY breaks $q^{1/2}$ (`b/2 → b/4`):** Whenever the off-diagonal Gram sum is a **degree-1 primitive character modulo a cubefree modulus**, `Submission.CubefreeBurgess.cubefree_charSum_all_k` breaks the Pólya–Vinogradov wall by a full **$2\times$ in the exponent** (`burgess_beats_polya_vinogradov_threshold`, `L1730`):
   - **Multi-prime Jacobi matrix** $M_{x,q} = (\frac{x}{q})$ ($x \in [1, H]$, distinct odd primes $q \in \mathcal{Q} \subset [Q/2, Q]$): for $q_1 \ne q_2$, the product $q_1 q_2 \le Q^2$ is squarefree (hence cubefree!), so the off-diagonal Gram sum $\sum_{x=1}^H (\frac{x}{q_1 q_2})$ is a **linear** primitive character sum with Burgess threshold $H = (Q^2)^{1/4+\delta} = Q^{1/2 + 2\delta}$, beating PV's $Q \log Q$ by a full factor of $2$ in the exponent!
   - **1D `LSB`-strip linear Legendre character sums** (`k ≤ 3b/4`, i.e., `k ≤ 191` on `secp256k1` and `k ≤ 390` on `P-521`).
   - Formalized cleanly in `burgess_gram_opNorm_le` (`L1705`) and `burgess_short_interval_floors` (`L1762`), delivering simultaneous spectral, margin, Forster sign-rank, and unbounded-weight `THR_W / MAJ_s ∘ RealLTF` exponential floors at $H = q^{1/4 + \delta}$!

### 1.3 `EllipticCoverage.Unconditional` & Smart $n = p$ Loophole Verdict

Inspecting `sulmone/ai-research/elliptic-interval-sums/` directly confirms:
- `EllipticCoverage.Unconditional` averages over primes $p \in [P, 2P]$ — applying `CubefreeBurgess` in the **prime variable $p$** via quadratic reciprocity, NOT in $x$ for a fixed curve over a fixed prime — and yields coverage for a natural density-1 set of primes of good reduction, with its own `README` explicitly noting no guarantee for a prescribed prime.
- More fundamentally, our Lean theorem `additiveEnergy_sumset_discrepancy_le` (`L2090`) proves purely from Cauchy–Schwarz on any finite abelian group $G$:
  $$\Bigl(\sum_{R \in S} r_{m,F}(R) - \frac{|S|}{|G|}|F|^m\Bigr)^2 \le |S|\Bigl(1 - \frac{|S|}{|G|}\Bigr)\Bigl(E_m(F) - \frac{|F|^{2m}}{|G|}\Bigr).$$
- Direct live experiment (`smart_anomalous_1009_vs_ordinary`, kernel-checked at `L702` + `results.json`) comparing the exact Smart anomalous curve $E_{\text{Smart}}: y^2 = x^3 + x + 79$ over $\mathbb{F}_{1009}$ ($\#E = 1009 = p$) against the ordinary $j=0$ curve $y^2 = x^3 + 7$ ($\#E = 1029$):
  - $E_2(F_x) / |F_x|^2$: `4.6012` (Smart) vs `3.6172` (ordinary)
  - $|2 F_x| / |E|$: `0.6293` (Smart) vs `0.4091` (ordinary)
  - $E_2(F_{\text{key}})$ for $F_{\text{key}} = \{kG : 1 \le k \le 32\}$: **`21856` vs `21856` (IDENTICAL!)**
  - $E_2(X(F_{\text{key}})) / H^2$: `2.7461` (Smart) vs `2.8398` (ordinary)
- **Verdict:** Additive energy $E_m(F)$ is group-agnostic and **does NOT separate `secp256k1`/`P-521` from Smart $n = p$**.

### 1.4 Major Positive Discovery: NIST `P-521` (`secp521r1`) Single-Key Exponential Floors

NIST `P-521` sits over the Mersenne prime $p_{521} = 2^{521} - 1$ (so the tail $2^{521} - p_{521} = 1$ is literally a single integer!). Using the degree-6 Weil–PV pair bound $(5 + 6 \ln p_{521})\sqrt{p_{521}} < 2^{271.59} < 2^{272}$ (`p521_weil_pv_pair_bound_lt_2pow272`, `L1845`) on the balanced split $(2^{396}, 2^{124})$ ($2^{520} < p_{521}$), we prove in `p521_single_key_exp_floors_396_124` (`L1885`) and `p521_muroga_weight_bounds` (`L2008`):

| Metric (ONE single `P-521` key!) | `secp256k1` (`256b`) | `secp384k1` (`384b`) | **NIST `P-521` (`521b`) — Wave 37A** |
|---|---:|---:|---:|
| Degree-6 Weil–PV pair bound $B_{\text{pair}}$ | $< 2^{139}$ | $< 2^{204}$ | **$< 2^{272}$** (exact $2^{271.585}$) |
| Optimal balanced split $(H, V)$ | $(2^{197}, 2^{58})$ | $(2^{293}, 2^{90})$ | **$(2^{396}, 2^{124})$** |
| Forster `signRank` & margin$^{-1}$ | $> 2^{28}$ | $> 2^{44}$ | **$> 2^{61}$** (exact $2^{61.5} \approx 3.26 \times 10^{18}$, **+33 bits over `secp256k1`!**) |
| Communication `UPP` | $\ge 29$ | $\ge 45$ | **$\ge 62$** |
| Unbounded-weight `THR_W / MAJ_s ∘ RealLTF` | $> 2^{22}$ | $> 2^{38}$ | **$> 2^{53}$** (dyadic, Lean-proved) / **$> 2^{55}$** (trig `stairConst ≤ 55.78`) |
| Completely unrestricted `THR_s ∘ RealLTF` (Muroga) | $s \ge 17$ | $s \ge 25$ | **$s \ge 31$** (dyadic: $30\lfloor\sqrt{31^{31}}\rfloor/2^{30} < 2^{53}$) / **$s \ge 32$** (trig: $31\cdot 2^{49} < 2^{54} < 2^{55}$) |

---

## 2. Leap 1B — Sharp `3.191539 d √n` PTF Average Sensitivity & First Unconditional Single-Key Sensitivity PTF Floors

Auditing `floration/bigOspeedrunning/average-sensitivity/verified/AverageSensitivity/` (Lagdive–Aglave–Damre's compensated coupling + exact binomial MAD + increasing-sequence Wallis product) and fusing it cleanly with `RhoFloor/PTFSensitivityFloor.lean`'s non-multilinear Hilbert–Schmidt Fourier grading, `evalPTF` affine lift, and DRST random-bucketing noise sensitivity yields a clean **$\sqrt{2\pi} \approx 2.506628\times$ sharpening** across the board:

1. **Finite-range compensated coupling (`compensated_coupling_at`, `L3021`; `compensated_coupling_finite_range`, `L3127`):**
   $$\mathbb{E}[D^2] + a\mathbb{E}[D^+] \le 4a\,\mathrm{MAD}(U) \implies \mathbb{E}[D^2] \le 4a\,\mathrm{MAD}(U)\frac{L+a}{L+2a},$$
   yielding `ptf_averageSensitivity_le_finite_range` (`L4393`):
   $$\mathrm{AS}(f) \le 8 d \,\mathrm{mad}(n)\,\frac{n + d}{n + 2d}.$$
2. **Exact Binomial MAD + Increasing-Sequence Wallis Absorption (`wallis_mul_central_sq`, `L2400`; `central_sq_mul_le`, `L2463`; `mad_block_le_sqrt`, `L2540`):**
   $(4k+1)c_k^2 \nearrow 4/\pi$ proves $2\pi\,\mathrm{mad}(n)^2 (n+d)^2 \le n(n+2d)^2$ for all $n \ge 0, d \ge 1$, giving (`ptf_averageSensitivity_le_eight_div_sqrt_two_pi`, `L4417`; `evalPTF_averageSensitivity_le_sharp_rat`, `L4531`):
   $$\mathrm{AS}(f) \le \frac{8}{\sqrt{2\pi}}\,d\sqrt{n} < \frac{476765550}{149384251}\,d\sqrt{n} \approx 3.191538244\,d\sqrt{n},$$
   certified directly from Mathlib's `Real.pi_gt_d20` (`cert_8_div_sqrt_two_pi_lt`, `L2565`) for **all** $n, d \in \mathbb{N}$ (no multilinearity or $n \ge 1, d \ge 1$ side conditions!).
3. **Sharp Boolean Noise Sensitivity (`ptf_noiseSensitivity_inv_nat_le_sharp`, `L4915`; `evalPTF_noiseSensitivity_le_eight_div_sqrt_pi`, `L5006`):**
   $$\mathrm{NS}_{1/q}(f) \le \frac{8}{\sqrt{2\pi}}\frac{d}{\sqrt{q}}, \qquad \mathrm{NS}_\eta(f) \le \frac{8}{\sqrt{\pi}}\,d\sqrt{\eta} \approx 4.5135\,d\sqrt{\eta} \quad (0 < \eta \le \tfrac{1}{2}),$$
   improving `PTFSensitivityFloor.lean`'s $8\sqrt{2}\,d\sqrt{\eta} \approx 11.3137\,d\sqrt{\eta}$ by the exact factor $\sqrt{2\pi}$.

### 2.1 HUGE EUREKA: First Unconditional Single-Key Sensitivity PTF Degree Floors (No Farkas LP Needed!)

Flipping bit $j \in \{0, \dots, b-1\}$ of a single $b$-bit $x$-coordinate pairs $x = u + 2^{j+1}v$ with $x + 2^j$. Our exact identity (`bitFlip_influence_eq_half_sub_pairSum`, `L5249`):
$$\mathrm{Inf}_j(\mathrm{boolSign}\circ f) = \frac{1}{2} - \frac{1}{2^b}\sum_{x : x_j = 0} \mathrm{boolSign}(f(x))\,\mathrm{boolSign}(f(x^{\oplus j}))$$
splits into $2^j$ arithmetic progressions (for low bits $j < m$) and $2^{b-1-j}$ contiguous intervals (for high bits $b - m \le j < b$), BOTH bounded by the degree-6 Weil–PV pair bound $B_{\text{pair}}$, with the entire $[p, 2^b)$ tail $T = 2(2^b - p)$ absorbed into the $-1$ of the geometric series $2^m - 1$ (`averageSensitivity_ge_of_lowHigh_pairSum_bound`, `L5331`)!

| Target Function / Curve | $n$ bits | Active Low + High Bits | Proved Single-Key $\mathrm{AS}$ Floor | Old $8 d \sqrt{n}$ Floor | **New $3.191539 d\sqrt{n}$ Floor (Lean-Proved!)** |
|---|---:|---:|---:|---:|---|
| **Single-Key `secp256k1` (`isValidSecpX`)** | 256 | $116 + 116$ | $\ge 115.0$ | $0.898 \Rightarrow$ **VACUOUS (`d ≥ 1`)** | **`2.252 ⇒ deg(P) ≥ 3`!** (`singleKey_secp256k1_of_pairSum_ptf_degree_ge_3`, `L5530`; also `257b` compressed `L5519`) |
| **Single-Key `secp384k1`** | 384 | $179 + 179$ | $\ge 178.0$ | $1.135 \Rightarrow d \ge 2$ | **`2.846 ⇒ deg(P) ≥ 3`** (`L5554`; ideal `I ≥ 192`: **`deg ≥ 4`**, `L5562`) |
| **Single-Key NIST `P-521` (`isValidP521X`)** | 521 | $248 + 248$ | $\ge 247.0$ | $1.353 \Rightarrow d \ge 2$ | **`3.391 ⇒ deg(P) ≥ 4`!** (`singleKey_p521_of_pairSum_ptf_degree_ge_4`, `L5585`) |
| `Parity 256` / `256`-pt compressed `secp256k1` | 256 | 256 | $256$ | $d \ge 2$ | **`deg(P) ≥ 6`** (`parity_256_ptf_degree_ge_6`, `L5438`; `L5465`) |
| `Parity 384` | 384 | 384 | $384$ | $d \ge 3$ | **`deg(P) ≥ 7`** (`parity_384_ptf_degree_ge_7`, `L5447`) |
| `Parity 521` / `521`-pt compressed `secp256k1` | 521 | 521 | $521$ | $d \ge 3$ | **`deg(P) ≥ 8`** (`parity_521_ptf_degree_ge_8`, `L5456`; `L5487`) |

Under the old constant `8`, single-key `secp256k1` sensitivity (`115 / 128 = 0.898 < 1`) could not even rule out linear halfspaces (`d = 1`)! Crossing the `√(2π)` threshold flips it straight from **vacuous** to **`deg(P) ≥ 3` on `secp256k1`** and **`deg(P) ≥ 4` on NIST `P-521`** completely unconditionally and without any Farkas LP certificate!

---

## 3. Leap 1C — Forensic Audit of `openai/math` Family 112 ($2^{\omega(\sqrt{n})}$ Depth-3 Circuit LB in $\mathsf{P}$)

Reading `openai/math` Problem 112 (`lean/docs/112.md`, `lean/ComparatorChallenges/DepthThree.lean`, and `main.pdf`):
- **Core engine:** Combines (1) the clause-count-independent **Signed-CNF Random Restriction Lemma** (Lemma 3.1 — which we *already* formalized in `RhoFloor/Depth3SignedCNF.lean`!), (2) **Disjoint Sunflower Sparsification** (Lemma 4.1, fusing Impagliazzo–Paturi–Zane with Dell–Husfeldt–Marx–Taslaman–Wahlén to hit width $k = \Theta(\sqrt{n})$ with $2^{\omega(\sqrt{n})}$ lower bound), and (3) a $\mathsf{P}$-computable parameter-indexed language where half the input bits select a $t$-wise independent polynomial-of-linear-hash slice over $\mathbb{F}_2[x]/(q)$ that defeats every small-width signed CNF.
- **Does it transfer unconditionally to `isValidSecpX`, `isValidP521X`, or `ECDLP`?** **NO.** To beat $2^{\Omega(\sqrt{n})}$ at width $k = \Theta(\sqrt{n})$, the random restriction leaves a live subcube of dimension $m = p n = O(\sqrt{n})$, whose total cardinality is $2^{O(\sqrt{n})}$. For a 256-bit or 521-bit prime $p$, $2^{O(\sqrt{n})} \ll p^{1/4} \ll p^{1/2}$ — completely invisible to both Burgess and Weil–PV character-sum engines!
- **Does it clear the Smart $n = p$ loophole?** **NO.** Family 112's own hard language is explicitly inside $\mathsf{P}$, just like Smart anomalous `ECDLP` and curve membership; therefore depth-3 OR–AND–OR circuit lower bounds of this type cannot distinguish hard `ECDLP` from Smart $n = p$.

---

## 4. Lean 4.36 & Zero-Float Verification Summary

- **Module:** [ShortIntervalBurgessAndPtfSharpFloor.lean](file:///home/futurepaul/.t3/worktrees/rhofloor/t3-fc8511de-6173ab1a58e6db82/RhoFloor/ShortIntervalBurgessAndPtfSharpFloor.lean) (`5,613` lines, `117` public theorems, builds cleanly in ~9 s via `LEAN_NUM_THREADS=2 lake build RhoFloor.ShortIntervalBurgessAndPtfSharpFloor` with **0 errors, 0 warnings**).
- **Axiom audit:** All `117/117` public theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`103` on all three, `2` on `[propext, Quot.sound]`, `12` kernel-computational certificates on `[propext]` only; **0 `sorry`, 0 `native_decide`, 0 custom axioms**).
- **Zero-float verifier:** `python3 sketches/colab-burgess-shortkey-p521/verify_exact_witnesses.py` passes **`ALL 106 EXACT ZERO-FLOAT WITNESS CHECKS PASSED 100%!`** (including the exact 521-bit `P-521` Frobenius Bézout witness, all 6 `j=0` cubic-character witnesses, Wallis MAD inequalities, `P-521` Muroga bounds, and every single-key / multi-point PTF degree inequality).
