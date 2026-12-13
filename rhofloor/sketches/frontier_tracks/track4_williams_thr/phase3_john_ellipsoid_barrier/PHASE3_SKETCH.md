# Track 4 Phase 3 Sketch — Breaking John's Ellipsoid (MVEE) & Gaussian Mean Width via Acute Safe Shells, and the Exact `SVD ↔ MVEE` Cantelli–Parseval Duality

**Scope & Hygiene Note:** All Phase 3 files live strictly inside [phase3_john_ellipsoid_barrier/](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/phase3_john_ellipsoid_barrier/). Phase 1 (`PROOF_DRAFT.md`, `MORNING_BRIEF.md`, `eraser7_verified_mub_barriers.py`) and Phase 2 files are untouched.

---

## 1. Verdict: John's Ellipsoid (MVEE) + Gaussian Mean Width Alone **CAN** Be Broken at `59.6%–81.2%` Negative — But Doing So Hands the Cloud Directly to `SVD`!

Using **acute (non-antipodal) positive-orthogonal safe shells** completely escapes the antipodal safe–safe horizontal radius cap ($r_s < 1/\sqrt{2}$), allowing safe vectors to sit at horizontal radius $r_s = 0.9330 > r_g$ while keeping every safe–safe inner product strictly positive!

### 1.1 Exact KKT Counterexamples Defeating *Both* Origin-MVEE and Affine-MVEE (`eraser9b_exact_mvee_kkt.py`)
Take $d = 64$, $R = d + 3 = 67$ (with two auxiliary axes for low-cap and north-pole pairs). Construct the **balanced acute safe shell** $U_{\mathrm{safe}}$ ($d + 5 = 69$ unit vectors):
- Positive coordinate axes: $u_{s, k} := c_s e_0 + r_s e_{1+k}$ ($1 \le k \le d$, **ONLY $+e_k$, no $-e_k$!**) at $c_s = 0.36, r_s = \sqrt{1 - 0.36^2} = 0.93295$.
- One balanced safe vector in the $-\mathbf{1}_d/\sqrt{d}$ direction: $u_{\mathrm{bal}} := c_s e_0 - r_s \frac{\mathbf{1}_d}{\sqrt{d}}$ (kills the affine $\mathbf{1}_d$-offset penalty while keeping $\langle u_{\mathrm{bal}}, v_{s, k} \rangle = c_s^2 - r_s^2/\sqrt{d} = 0.1296 - 0.1088 = +0.0208 > 0$!).
- Standard north-pole pair ($c_{\mathrm{np}}, \pm 0.05 e_{d+2}$) and low-cap pair ($c_{\mathrm{low}} = 0.25, \pm r_{\mathrm{low}} e_{d+1}$).

Inside this safe shell, embed a **Hadamard-rotated equilateral triangle** ($3$ unit vertices in $\operatorname{span}(h_1, h_2) \perp \mathbf{1}_d$, pairwise inner product $-1/2$, zero horizontal mean!) at $c_g = 0.54, r_g = 0.84166 < r_s$ (with $M = 400$ copies per vertex, optionally perturbed by `sigma = 1e-4` zero-mean jitter so all $N = 1{,}269$ vectors are **strictly pairwise distinct**!).

**Exact KKT verification** ([eraser9b_exact_mvee_kkt.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/phase3_john_ellipsoid_barrier/eraser9b_exact_mvee_kkt.py), `0.42s`, Wolfe away-step Khachiyan converged to `< 1e-6` KKT tolerance on $U_{\mathrm{safe}}$ alone):

| Construction (`d = 64`, distinct `sigma = 1e-4`) | `min_safe` | Exact `neg %` | Exact Origin-MVEE KKT (`max_g(guilty)` vs `dim`) | Exact Affine-MVEE KKT (`max_g(guilty)` vs `dim`) | Random Gaussian (`5,000` trials) | `MWU(25)` | `SVD` strict hits |
|---|---|---|---|---|---|---|---|
| **Phase 1 Thm 1 (Centered-Simplex MUB, `R=67`)** | `+0.00568` | **`54.67%`** | **CAUGHT (`134/134`, `93.9%` dual mass!)** | **CAUGHT (`134/134`, `92.9%` dual mass!)** | **CAUGHT (`80.35%`, `W_g > W_s`)** | `0/50` | **`0/134`** |
| **Phase 3 `9B-Tri` (Balanced Acute + Hadamard Triangle, `R=67, N=1,269`)** | `+0.02080` | **`59.61%`** | **`57.76 << 67` (`u_guilty == 0` EXACT!)** | **`58.95 << 68` (`u_guilty == 0` EXACT!)** | **`2.38%`** (`W_s=2.209` vs `W_g=0.861`, $\to 0$ as $d \to \infty$) | **`0/50`** | **CAUGHT (`4/134`)** |
| **Phase 3 `9B-Rank1` (Balanced Acute + Rank-1 Hadamard, `R=65, N=666`)** | `+0.02080` | **`81.16%`** | **`45.88 << 65` (`u_guilty == 0` EXACT!)** | **`57.67 << 66` (`u_guilty == 0` EXACT!)** | **`0.52%`** (`W_s=2.197` vs `W_g=-0.016`) | `50/50` | **CAUGHT (`1/130`)** |

Because `max_g(guilty) << dim` strictly at the exact KKT optimum of $U_{\mathrm{safe}}$, strict log-det convexity implies **$\mathrm{MVEE}(U) \equiv \mathrm{MVEE}(U_{\mathrm{safe}})$ with identically ZERO guilty dual weight and ZERO guilty boundary contact points**, for BOTH Origin-MVEE and Affine-MVEE simultaneously!

---

## 2. The Exact `SVD ↔ MVEE` Cantelli–Parseval Duality Law

Why did `9B-Tri` defeat **MVEE + Gaussian + MeanCam + MWU** simultaneously, yet immediately get caught by **`SVD`** (`4/134`), whereas Theorem 1 defeated **`SVD + Tilt + MeanCam + MWU`**, yet immediately got caught by **`MVEE`** (`134/134`)?

**Three-line Cantelli–Parseval proof (exact Wall against simultaneous isotropic hiding):**
1. To avoid creating large spectral spikes caught by **`SVD`**, the guilty vectors must spread **isotropically** across $\Omega(d)$ horizontal dimensions ($AA^\top = BB^\top = \frac{m}{d-1} P_{\mathbf{1}^\perp}$, zero mean $A\mathbf{1} = B\mathbf{1} = 0$).
2. For *any* such zero-mean isotropic pair $(A, B)$, the random cross-inner-product $Z := \langle a_i, b_j \rangle$ has $\mathbb{E}[Z] = 0$ and exact second moment
   $$\sigma^2 := \mathbb{E}[Z^2] = \frac{1}{m^2}\operatorname{Tr}(AA^\top BB^\top) = \frac{1}{d - 1}.$$
   By **Cantelli's one-sided inequality**, achieving $> 50\%$ negative guilty pairs ($\Pr[Z < -c_g^2/r_g^2] > 1/2$) **unconditionally forces**:
   $$\frac{c_g^2}{r_g^2} < \sigma = \frac{1}{\sqrt{d - 1}}.$$
3. Against *any* flat-entry coordinate safe shell (even **acute non-antipodal** $+e_k$!), safe–guilty positivity requires $\frac{c_s}{r_s}\cdot\frac{c_g}{r_g} > \frac{1}{\sqrt{d - 1}}$. Dividing by Cantelli's ceiling immediately forces:
   $$\frac{c_s}{r_s} > \frac{1/\sqrt{d-1}}{c_g / r_g} > \frac{c_g}{r_g} \;\Longrightarrow\; \mathbf{r_s < r_g \text{ ALWAYS!}}$$
   Thus **no zero-mean isotropic flat-entry guilty block with $> 50\%$ negative pairs can fit inside the horizontal $\ell_2$-radius of an acute coordinate safe shell** — it bulges diagonally outside and gets caught by **John's Ellipsoid (MVEE)**! Conversely, shrinking $r_g < r_s$ to hide inside MVEE forces strongly negative cross-inner-products (like $-1/2$ on a 2D triangle), concentrating guilty mass into a low-dimensional subspace whose spectral spike is immediately caught by **`SVD`**!

---

## 3. Sharp Open Frontier Question (Next Step If Pursued)

**Does the *combined* deterministic $O(N \cdot \mathrm{poly}(R))$ camera (`SVD + Origin-MVEE + Affine-MVEE`) catch EVERY $> 50\%$-negative cloud in $\mathbb{S}^{R-1}$?**
- Notice why naive tricks fail to break `SVD + MVEE`: packing $B \ge 2$ orthogonal triangles to dilute the SVD eigenvalue drops the negative fraction to $\le \frac{2}{3B} \le \frac{1}{3} < \frac{1}{2}$; inflating safe-shell multiplicity to drown the 2D triangle's SVD eigenvalue pushes $N_{\mathrm{safe}} > N_{\mathrm{guilty}}$ and kills $> 50\%$ negative mass!
- Remaining escape hatches to test adversarially next: (a) **non-coordinate / non-flat safe shells** (e.g. an $O(R)$-point spherical code or non-spherical ellipsoid) paired with a *moderately* low-rank ($k \ll d$, say $k = O(1)$ or $k = \sqrt{d}$) guilty core? Wait: if $k$ is small, the guilty SVD eigenvalue is $\frac{N_g}{k} r_g^2$, which STILL dwarfs the safe shell's $\frac{N_s}{d} r_s^2$ by a factor of $\frac{d}{k}\frac{N_g}{N_s} \gg 1$! (b) **Negative-mean / unbalanced** guilty clouds — immediately caught by `MeanCam`!
- So testing whether **`SVD + MVEE + MeanCam`** has *any* $> 50\%$-negative counterexample at all — or admits a **universal geometric theorem** — is now a genuinely exciting, razor-sharp open question!

---

## 4. Phase 4 Finale: Intermediate-Dim Sweep & Exact Algebraic Impossibility for Combined `SVD + MVEE` (`eraser10_svd_plus_mvee_duality.py`)

We explicitly tried to break the **combined `SVD + Origin-MVEE + Affine-MVEE`** camera in [eraser10_svd_plus_mvee_duality.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track4_williams_thr/phase3_john_ellipsoid_barrier/eraser10_svd_plus_mvee_duality.py) (`1.22s`) by sweeping intermediate guilty subspace dimensions $k \in \{2, 3, 4, 8, 15, 16, 32, 63\}$ inside $d = 64$ balanced acute safe shells (testing regular $k$-simplices, centered-simplex MUBs, Hadamard vs. coordinate embeddings, and safe/guilty multiplicity ratios down to `p_- = 50.12%`).

### 4.1 Sweep Results — **ZERO Survivors (`0 / 14` Fooled Combined `SVD + MVEE`)**

| Guilty Family ($d = 64$, $p_- > 50\%$) | $k$ | `p_neg` | `SVD` hits | `OrigMVEE` (`max_g / 67`) | `AffMVEE` (`max_g / 68`) | Combined Verdict |
|---|---:|---:|---:|---:|---:|---|
| Hadamard $k$-Simplex | `2` | `52.01%` | **`4`** | `56.25` (fooled) | `57.70` (fooled) | **CAUGHT (`SVD`)** |
| Hadamard $k$-Simplex | `4` | `52.20%` | **`8`** | `65.78` (fooled) | `66.47` (fooled) | **CAUGHT (`SVD`)** |
| Hadamard $k$-Simplex | `8` | `52.06%` | **`16`** | **`81.48`** (caught) | **`88.11`** (caught) | **CAUGHT (both)** |
| Hadamard $k$-Simplex | `32` | `53.33%` | **`64`** | **`263.54`** (caught) | **`294.41`** (caught) | **CAUGHT (both)** |
| Hadamard MUB ($q=2$) | `3` | `50.53%` | **`6`** | `61.49` (fooled) | `62.11` (fooled) | **CAUGHT (`SVD`)** |
| Hadamard MUB ($q=4$) | `15` | `50.67%` | **`30`** | `66.32` (fooled) | `67.03` (fooled) | **CAUGHT (`SVD`)** |
| Hadamard MUB ($q=8$) | `63` | `50.64%` | **`126`** | **`70.45`** (caught) | **`72.34`** (caught) | **CAUGHT (both)** |
| Multiplicity edge ($M_s=10, M_g=1500$) | `2` | `50.12%` | **`4`** | `57.76` (fooled) | `58.95` (fooled) | **CAUGHT (`SVD`)** |

### 4.2 Exact Algebraic Impossibility Proof (For Isotropic $k$-Dim Guilty Clouds Inside Flat Acute Shells)
Why did **every** $k$ and **every** multiplicity ratio $(M_s, M_g)$ get caught? Because `SVD` stealth, `MVEE` stealth, and `p_- > 50%` **cannot coexist algebraically**:
1. **Multiplicity cannot hide $W$ from `SVD`:** Because $G_{\mathrm{safe}}|_{\mathbf{1}^\perp} = M_s r_s^2 I_{d-1}$ is isotropic, adding *any* positive guilty Gram $G_{\mathrm{guilty}}|_W = \frac{N_g r_g^2}{k} P_W$ makes $W$ the **exact top-$k$ eigenspace of $G_U$ for every $M_s, M_g > 0$** (verified down to `p_- = 50.12%`: `SVD = 4` unchanged!).
2. **`SVD` stealth vs. Cantelli kills all $k \le d - \sqrt{d}$:** Along any incoherent eigenvector $w \in W$ ($\|w\|_\infty = 1/\sqrt{d}$), Parseval forces a guilty vector with $|\langle w, r_g a_i \rangle| \ge r_g / \sqrt{k}$, whereas safe vectors project to $r_s / \sqrt{d}$. Thus `SVD` stealth requires $r_s/\sqrt{d} > r_g/\sqrt{k} \implies r_g^2 < k/d \implies c_g^2/r_g^2 > d/k - 1$. Meanwhile, Cantelli's one-sided bound for $> 50\%$ negative pairs on isotropic $W$ forces $c_g^2/r_g^2 < 1/\sqrt{k}$. Simultaneous feasibility requires
   $$\frac{d}{k} - 1 < \frac{1}{\sqrt{k}} \;\Longleftrightarrow\; \mathbf{d < k + \sqrt{k}},$$
   which is **impossible for all $k \le d - \sqrt{d}$**!
3. **`MVEE` catches the remaining near-full-dim regime $k \approx d - 1$:** As proved in §2, at $k = d - 1$ safe–guilty positivity divided by Cantelli's ceiling forces **$r_s < r_g$ unconditionally**, pushing the guilty cloud strictly outside the safe John ellipsoid!

*(Honest scope caveat: this proves an exact duality impossibility for isotropic $k$-dim guilty clouds inside flat coordinate acute shells, NOT yet an unconditional theorem for arbitrary non-isotropic or non-coordinate clouds in $\mathbb{S}^{R-1}$.)*

