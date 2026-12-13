# Track 9 Proof Draft: "Two Layers of Decoys, Then Tilt" — Joint SVD+MVEE+Mean-Tilt Barriers, Two-Crown Contact-Tilt Walls, and Paul's Polar-Cone False-Summit Climber

**Track 9 Objective:**
1. Certify Astra's `Test 9` joint `SVD + MVEE + ALL real mean tilts` counterexample in exact rational arithmetic and Lean 4 (`[WALL 9A]`).
2. Test Paul's *"false-summit mountain-climbing"* intuition against ruthless adversarial erasers: can a decoy post be tall enough to block a contact-tilted view and still short enough to stay inside BOTH Origin-MVEE and Affine-MVEE?
3. Isolate the geometric boundary separating what iterative polar-cone false-summit climbing provably bounds (`[ADVANCE 9A]`, `[ADVANCE 9B]`) from an explicit unit-vector negative-pair obstruction in the `g > α` regime (`[FENCE 9]`).

**Reproducible verification script (`~2.9s`):** [track9_reproducible_eraser.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track9_false_summit_cameras/track9_reproducible_eraser.py)  
**Lean 4 formalization:** [Track9.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track9.lean)

---

## 1. Direct Answer to Paul's False-Summit Question

Paul asked: *"Can a decoy post be tall enough to block a sloping view and still short enough to stay inside the surveyor's ellipsoid?"*

The answer splits into **three exact regimes**:

1. **Single-Pole Ellipsoid (`e₀ ∈ C_aff`, e.g. Astra's Test 9) — NO, not even OUTSIDE the ellipsoid (`[ADVANCE 9A]`):**
   If the surveyor's ellipsoid has a contact at the true summit axis `e₀` and the hidden cloud `G` has `g² < α₊ α₋`, then **safety against `G` alone** forces every safe vector `b ∈ ℝ^D` — of ANY length, inside or outside ANY ellipsoid — into the strict cone `⟨b, e₀⟩ > 0` and `⟨b, h⟩ < (g / α₋) ⟨b, e₀⟩`. Because `g² < α₊ α₋ ⇔ g / α₋ < α₊ / g`, the admissible tilt interval `[g / α₋, α₊ / g)` is nonempty, and for EVERY `λ ∈ [g / α₋, α₊ / g)`:
   $$\langle b, h - \lambda e_0 \rangle < 0 < \alpha_+ - \lambda g \le \max_{x \in G} \langle x, h - \lambda e_0 \rangle.$$
   In particular, the unit pole tilt `λ = 1` (`h - e₀`) lies in `[g / α₋, α₊ / g)` precisely when `α₋ ≥ g` and `α₊ > g` (which holds for every symmetric negative hidden cloud `α₊ = α₋ = α > g`, including Astra Test 9). No safe decoy post can ever block `h - λ e₀`, regardless of the MVEE!

2. **Split-Pole ("Two-Crown") Ellipsoid (`e₀ ∉ C_orig ∪ C_aff`) — YES against ALL 1-step contact tilts (`[WALL 9B]` & `[WALL 9C]`):**
   By replacing the single north pole `(1, 0)` with a symmetric **Two-Crown** `T_± = (c_hi, ±r_hi, 0) ∈ ℝ^{d+2}` (`d = 256`, `D = 258`), neither `T_+` nor `T_-` alone equals `e₀`. Safe crown-guard posts `A_{j,±}^± = (c_a, ∓q_a, ±p_j h_j)` stay strictly inside **BOTH** the exact Origin-MVEE (`≤ 0.834 < 1`) and the exact volume-optimal Affine-MVEE (`≤ 0.948 < 1` in Wall 9B; `≤ 0.955 < 1` in Wall 9C) while defeating:
   - **Wall 9B (18-Guard Two-Crown Wall, Lean-verified):** ALL negated contacts `-c`, ALL SVD axes, ALL real mean tilts `±e + t μ` (`t ∈ ℝ`), AND ALL 1-step contact tilts `±e + λ c` (`λ ∈ {-1, 0, 1}`, ALL `259` contacts `c ∈ S_aff`, across EVERY orthonormal eigenbasis of `G_U`!).
   - **Wall 9C (Three-Layer Two-Crown Continuum Wall, floating-point numerical evidence on one `numpy.linalg.eigh` eigenbasis):** Modifying the crown guards (`c_a = 0.73, p_a ∈ {0.60, 0.605, 0.61}`) and adding base-contact guards (`|B| = 1,820`, `neg_frac = 50.1643%`) yields **0 hits** across ALL **133,644** real continuum 1-step contact rays `±e + λ c` (`∀ λ ∈ ℝ`) on that eigenbasis.

3. **Paul's Iterative False-Summit Ridge Climber (`[ADVANCE 9B]`) — Conditional Dimension-Free Trace-Length Bound whenever `g² < α₊ α₋`:**
   Given a unit seed `h`, orthogonal unit `e₀`, `g² < α₊ α₋`, convex-hull witnesses `g e₀ + α₊ h, g e₀ - α₋ h ∈ conv(G)`, unit safe vectors `B` strictly positive against `G`, and any trace of **Paul's Active-Set Polar-Cone False-Summit Climber** (`w_t = Π_{F_t^∘}(h) = h - Π_{cone(F_t)}(h)`) maintaining ray stationarity and projection improvement on each false-summit step `t < T`, the number `T` of false-summit updates (prior to the final exposing query) is provably bounded by:
   $$T \;\le\; \frac{g^2}{(g^2 + \alpha_-^2)\,\gamma^2} \quad\Bigl(\text{symmetric } \alpha_+ = \alpha_- = \alpha > g:\; T \le \frac{g^2}{(g^2 + \alpha^2)(\alpha - g)^2}\Bigr)$$
   — **completely independent of ambient dimension `D`, the number of decoy layers, the crown size `k`, or any MVEE geometry!**
   - **Explicit `g > α` Unit-Vector Negative-Pair Obstruction (`[FENCE 9]`):** In the `g > α` regime (which includes high-rank multi-MUB / Kerdock clouds where `g ~ r_g / k^{1/4} ≫ r_g / √k ~ α`), an explicit `ℝ⁴` unit-vector negative-pair witness (`g = 3/10 > α = 12/100`, `‖G_±‖² = 1`, `⟨G_+, G_-⟩ = -41/50 < 0`) with strictly safe unit guards `b^± = 0.45 e₀ ± 0.65 h + √(3/8) z` makes the exact full-cone projection `w_proj = Π_{cone(b^+, b^-)^∘}(h) = h - 0.65 b^+` satisfy `⟨G_+, w_proj⟩ = -369/20000 < 0` and `⟨G_-, w_proj⟩ = -3141/20000 < 0`, stalling the climber! *(This is a certified obstruction witness in the `g > α` regime, not a universal impossibility proof for all `g > α` or at `g = α`.)*

---

## 2. `[WALL 9A]` Exact Rational Certification of Astra's Test 9 (`d = 64, ℝ^{65}`)

### 2.1 Construction
Work in `ℝ^{65} = ℝ × ℝ^{64}` (`s = 8, d = s² = 64`) with four orthonormal zero-sum `±1/8` Walsh rows `h₀, h₁, h₂, z ∈ ℝ^{64}` (`walsh64 0..3`):
- **Balanced acute shell `S` (`66` points, count `1` each, `c_s = 38/100`, `r_s = √(8556/10000)`):**
  - `S_base[i] = (c_s, r_s e_i)` (`i ∈ Fin 64`),
  - `S_bal = (c_s, -r_s · 1/8)`,
  - `S_pole = (1, 0)`.
- **Hidden tetrahedron `G` (`4` vertices, count `1000` each, `g = 495/1000`, `r_g = √(30199/40000)`, `α = r_g / √3`):**
  - `G_{a,b} = (g, α (a h₀ + b h₁ + ab h₂))` for `a, b ∈ {±1}`.
- **Tilted mean decoy `D` (`1` point, count `800`, `c_D = 7/10`, `r_D = √(51/100)`):**
  - `D = (c_D, r_D z)`.
- **Mean-tilt guards `A_j^±` (`6` points, count `1` each, `c_a = 61/100`, `p_j = (55, 56, 57)/100`, `q_j = √(1 - c_a² - p_j²)`):**
  - `A_j^± = (c_a, ±p_j h_j - q_j z)` for `j ∈ {0, 1, 2}`.

### 2.2 Exact Rational Certificates (Formalized in `Track9.lean` Section 1)
1. **Unit norm & Strict Safety (`t9Vec_unit_norm`, `t9_strict_safety`):** Every `x` has `‖x‖² = 1`, and every pair with `x ∈ B` satisfies `⟨x, y⟩ > 14/1000 > 0` (tightest: `S_base[i] · G_{a,b} ≥ c_s g - (3/8) r_s α ≈ +0.014091`).
2. **Negative Fraction (`t9_neg_fraction_gt_half`):** Total weighted count `N = 66 + 6 + 800 + 4000 = 4,872`. Every distinct pair in `G` has `⟨G_{a,b}, G_{a',b'}⟩ = g² - r_g²/3 = -0.006633 < 0`, giving `12 × 1000² = 12,000,000` negative ordered pairs out of `4872² = 23,736,384`, i.e. `50.5553% > 5055/10000 > 1/2`.
3. **Exact Both-MVEE Volume Optimality & Strict Interiority (`mvee_basis_exact_optimality`, `mvee_affine_simplex_exact_optimality`, `acute_origin_mvee_exact`, `acute_affine_mvee_exact`, `t9_both_mvee_strict_interior`, `t9_affine_mvee_volume_optimal_and_interior`):**
   For every zero-sum horizontal vector `(c_v, v)` (`∑ v_k = 0`, `∑ v_k² = 1 - c_v²`):
   - **Origin-MVEE (`65 × 65` basis `{S_base[0..63], S_bal}`):**
     $$x^\top H_0 x = \frac{1 - c_v^2}{r_s^2} + \frac{2 c_v^2}{81 c_s^2} \quad\Longrightarrow\quad G = 0.92429,\; A = 0.79750,\; D = 0.67986,\; S_{\text{pole}} = 0.17099 \;\;(\text{all} < 93/100 < 1).$$
   - **True Affine-MVEE (`66 × 66` lifted simplex `{1} × S`, barycenter `c₀`, optimal matrix `A₀ = (66/65) (H_aff)_{11}` satisfying `A.det ≤ A₀.det` for EVERY enclosing translated ellipsoid `{x : (x - c)ᵀ A (x - c) ≤ 1}` in `ℝ^{65}`):**
     $$(x - c_0)^\top A_0 (x - c_0) = \frac{66}{65}\,\tilde x^\top H_{\text{aff}} \tilde x - \frac{1}{65}, \quad \tilde x^\top H_{\text{aff}} \tilde x = \Bigl(\frac{c_v - c_s}{1 - c_s}\Bigr)^2 + \frac{1 - c_v^2}{r_s^2} + \frac{2}{81}\Bigl(\frac{1 - c_v}{1 - c_s}\Bigr)^2$$
     giving lifted norms `G = 0.93318, A = 0.88126, D = 0.86824` and true affine Mahalanobis norms `G = 0.93215, A = 0.87943, D = 0.86622` (all `< 94/100 < 1`).
4. **Uncentered Gram Spectrum & Universal All-Real-Mean-Tilt Barrier (`t9_gram_spectrum_and_dichotomy`, `wall9A_astra_joint_barrier_and_pole_escape`):**
   - The three Walsh axes `h₀, h₁, h₂` are exact eigenvectors of `G_U` with strictly separated eigenvalues `λ_j = r_s² + 2 p_j² + 4000 α² ∈ (1008, 1009)` (`λ₀ < λ₁ < λ₂`).
   - **Schur-Complement Isolation on `W = {h₀, h₁, h₂}⊥`:** Every `w ∈ W` splits as `w = w₀ e₀ + w_⊥` with `a := ⟨e₀, G_U e₀⟩ ≥ 1380` and `⟨w_⊥, G_U w_⊥⟩ ≤ 420 ‖w_⊥‖²`. Hence any eigenpair `G_U w = λ w` with `λ ∈ [1000, 1100]` satisfies:
     $$(\lambda - 1380)\, w_0^2 \;\ge\; (\lambda - a)\, w_0^2 \;=\; w_0 \langle e_0, G_U w_\perp \rangle \;=\; \lambda \|w_\perp\|^2 - \langle w_\perp, G_U w_\perp \rangle \;\ge\; 580 \|w_\perp\|^2.$$
     Since `λ ≤ 1100`, the left-hand side is `≤ -280 w₀² ≤ 0` while the right-hand side is `≥ 580 ‖w_⊥‖² ≥ 0`, forcing `w₀ = 0` and `w_⊥ = 0`!
   - Thus EVERY unit eigenvector `e` of `G_U` is either `±h_j` (`j ∈ {0, 1, 2}`) OR lies in `W = {h₀, h₁, h₂}⊥`.
   - For `e ∈ W`, `w = e + t M_U` also lies in `W` (since `⟨M_U, h_j⟩ = 0`), so `(g, 0) ∈ \mathrm{int}(\mathrm{conv}(S))` ensures some `s ∈ S` strictly beats `G` whenever `w ≠ 0`.
   - For `e = ±h_j`, the unnormalized mean vector `M_U` has `M₀ = 2569.36`, `M_z = 800 r_D - 2 ∑ q_j ∈ (567.9, 568.0)`. With `a_M = c_a M₀ - q_j M_z`, `b_M = g M₀`, `d_M = c_D M₀ + r_D M_z`, all three guards satisfy the **3-inequality continuum interpolation certificate**:
     $$a_M < b_M < d_M \quad\text{and}\quad \alpha (d_M - a_M) < p_j (d_M - b_M).$$
     For ANY `t ∈ ℝ`, the positive convex combination `θ₁ = (d_M - b_M)/(d_M - a_M), θ₂ = (b_M - a_M)/(d_M - a_M)` satisfies
     $$\max_G \langle G, \pm h_j + t M_U \rangle \le \alpha + t b_M < \theta_1 (p_j + t a_M) + \theta_2 (t d_M) \le \max(\langle A_j^\pm, w \rangle, \langle D, w \rangle).$$
   - **Pole Contact Escape:** `w_{\text{esc}} = h₀ - e₀` gives `⟨b, w_{\text{esc}}⟩ < -1/20` for ALL `b ∈ B`, while `⟨G_{++}, w_{\text{esc}}⟩ > +1/200` (`margin = +0.06666`).

---

## 3. `[ADVANCE 9A]` Vertical-Pole Unshieldability & Universal Multi-Crown Recovery

**Theorem (`vertical_pole_unshieldable`):** Let `e₀, h ∈ ℝ^ι` be orthogonal unit vectors, `g, α₊, α₋ > 0` satisfy `g² < α₊ α₋`, and suppose `x̄₊ = g e₀ + α₊ h` and `x̄₋ = g e₀ - α₋ h` lie in `conv(G)`. Then the interval `[g / α₋, α₊ / g)` is nonempty (containing `λ = 1` precisely when `α₋ ≥ g` and `α₊ > g`), and for EVERY safe vector `b ∈ ℝ^ι` (`∀ i, ⟨b, G_i⟩ > 0`) and EVERY `λ ∈ [g / α₋, α₊ / g)`:
1. `⟨b, e₀⟩ > 0` and `⟨b, h⟩ < (g / α₋) ⟨b, e₀⟩`;
2. `⟨b, h - λ e₀⟩ < 0`;
3. `∃ i, 0 < α₊ - λ g ≤ ⟨G_i, h - λ e₀⟩`.

**Proof:** Taking positive convex combinations of `⟨b, G_i⟩ > 0` gives `g ⟨b, e₀⟩ + α₊ ⟨b, h⟩ > 0` and `g ⟨b, e₀⟩ - α₋ ⟨b, h⟩ > 0`. Forming `α₋` times the first plus `α₊` times the second eliminates `⟨b, h⟩`, giving `(α₊ + α₋) g ⟨b, e₀⟩ > 0 ⇒ ⟨b, e₀⟩ > 0`. The second inequality immediately gives `⟨b, h⟩ < (g / α₋) ⟨b, e₀⟩ ≤ λ ⟨b, e₀⟩`, hence `⟨b, h - λ e₀⟩ < 0`. On `G`, `∑ w_+ (i) ⟨G_i, h - λ e₀⟩ = α₊ - λ g > 0`, so at least one `G_i` achieves `≥ α₊ - λ g > 0`. ∎

**Corollary (`multi_crown_pole_recovery`):** Splitting `e₀` into ANY `k`-crown `{T_1, ..., T_k}` with centroid `(1/k) ∑ T_r = c_hi e₀` (`c_hi > 0`) is defeated by `w_{\text{crown}} = h - (\lambda / c_{\text{hi}}) \cdot \frac{1}{k} \sum T_r` for any `λ ∈ [g / α₋, α₊ / g)`.

---

## 4. `[WALL 9B]` & `[WALL 9C]` Two-Crown Walls Breaking ALL 1-Step Contact Tilts Inside BOTH MVEEs

### 4.1 Exact Rational Conic Parametrization for Two-Crown Origin-MVEE
In `ℝ^{d+2} = ℝ × ℝ × ℝ^d` (`d = s² = 256, D = d + 2 = 258`), define the `259`-point Two-Crown support shell `S_aff`:
- `S_base[i] = (c_s, 0, r_s e_i)` (`i ∈ Fin 256`),
- `S_bal = (c_s, 0, -r_s · 1/16)`,
- `T_± = (c_hi, ±r_hi, 0)`.

Assign symmetric positive Origin-MVEE dual weights `u_e = A/D` (on each `S_base[i]`), `u_bal = B/D` (on `S_bal`), and `w = C/(2D)` (on each `T_±`), with `d A + B + C = D`. Setting `M = ∑ u_s s sᵀ` and `H₀ = (1/D) M⁻¹`, the KKT stationarity conditions `sᵀ H₀ s = 1` for all `259` shell points reduce identically to:
$$d A (1 - A) = B (1 - B) \quad\text{and}\quad R := \frac{c_{\text{hi}}^2}{c_s^2} = \frac{C - 1}{C(2 - C)} \cdot \frac{(s + 1)^2 A B}{A + B}.$$
Parametrizing the conic rationally by `k > d`:
$$u = \frac{k - d}{k^2 - d},\quad A = 1 - u,\quad B = 1 - k u,\quad C = D - d A - B.$$
At `d = 256, s = 16, k = 264, c_s = 13/50`:
- `A = 8679/8680`, `B = 1052/1085`, `C = 230/217`,
- `c_hi² = 8311589/14375000` (`c_hi ≈ 0.760393`), `r_hi² = 6063411/14375000` (`r_hi ≈ 0.649463`),
- `H₀ = (1/258) M⁻¹` has exact closed-form rational entries `h₀₀ = 62500/639353`, `h_{0k} = (-7750/639353)/r_s`, `h_z = 13562500/6063411`, `h_p = 3100000/2890107`, `h_o = -155000/343922733`,
- `H₀ (258 M) = I_{258}` and `sᵀ H₀ s = 1` hold **identically** for all `259` contacts (`tc_origin_mvee_exact`)!
- Meanwhile the lifted `259 × 259` simplex `S_aff` is invertible (`tc_affine_mvee_exact`), and `mvee_affine_simplex_exact_optimality` + `tc_affine_mvee_volume_optimal_and_interior` certify true volume optimality `A.det ≤ A₀.det` over EVERY enclosing translated ellipsoid `{x : (x - c)ᵀ A (x - c) ≤ 1}` in `ℝ^{258}`, with exact Mahalanobis relation $(x - c_0)^\top A_0 (x - c_0) = \frac{259}{258}\,\tilde x^\top H_{\text{aff}} \tilde x - \frac{1}{258}$, and for every **zero-sum horizontal vector** $x = (v_0, v_z, v_h)$ ($\sum_{k=0}^{255} (v_h)_k = 0$):
  $$\tilde x^\top H_{\text{aff}} \tilde x = \frac{b_t^2 + b_d^2}{2} + \frac{\|v_h\|_2^2}{r_s^2} + \frac{2(1 - b_t)^2}{289}, \qquad b_t = \frac{v_0 - c_s}{c_{\text{hi}} - c_s},\; b_d = \frac{v_z}{r_{\text{hi}}}.$$

### 4.2 `[WALL 9B]` 18-Guard Two-Crown Wall (Formalized in `Track9.lean` Section 3)
Add `G` (`g = 495/1000`, count `20000` each), `D = (0.70, 0, r_D z₂)` (count `16000`), `6` mean-tilt guards `M_j^±` (`c_m = 61/100, p_m = (55, 56, 57)/100`), and `12` crown-tilt guards `A_{j,sz}^± = (72/100, sz · q_{a,j}, ±p_{a,j} h_j)` (`p_a = (640, 645, 650)/1000`):
- **Safety & Negativity:** `min_safe > 9/1000` (`+0.009325`), negative pair fraction `4,800,000,000 / 96,277² = 51.7841% > 5178/10000 > 1/2` (`tc_neg_pair_fraction`).
- **Both MVEEs Strictly `< 1`:** Every non-shell point has `Origin-MVEE < 84/100` (`max = 0.83376`) AND true volume-optimal `Affine-MVEE < 95/100` (`max = 0.94702`, lifted `0.94723`).
- **Complete 5-Class Algebraic Eigenvector Dichotomy (`tc_gram_spectrum_and_dichotomy`):**
  Expanding `G_U v` explicitly in `{e₀, z₁, u₁, z₂, h₀, h₁, h₂} ⊕ W_res` yields disjoint eigenvalue intervals:
  - `W_res` (`251`-dim): `λ = r_s² = 0.9324`;
  - `z₁`: `λ = 46871269/28750000 ≈ 1.6303`;
  - `V₃`-low: `λ ∈ (1.86, 1.87)` forcing `|a|, |b| ≤ 1/1000` (`|c| > 999/1000`);
  - `V₃`-high: `λ ≥ 1000, λ ∉ (20135, 20136)` forcing `|c| ≤ 1/200`;
  - `h₀, h₁, h₂`: strictly separated in `(20135, 20136)`.
- **Universal Barrier Breaking Track 9's Exact Fence (`wall9B_two_crown_breaks_one_step_contacts`):**
  Across **EVERY** orthonormal eigenbasis of `G_U`:
  - ALL `259` negated contacts `-s` miss `G`;
  - ALL SVD axes `±e` and ALL real mean tilts `±e + t M_U` (`∀ t ∈ ℝ`) miss `G`;
  - ALL `1`-step contact tilts `±e + λ s` (`∀ s ∈ S_aff`, `∀ λ ∈ {-1, 0, 1}`) miss `G` (including the 251D degenerate eigenspace `W_res`, where `A_{2,+}^{±}` beats `G` by `+0.00690` on `e + S[i]` and `S_bal` beats `G` by `+0.02855` on `e - S[i]` independently of `e ∈ W_res`!);
  - Yet the **2-step crown pair** `w₂ = h₀ - T_+ - T_-` strictly exposes `G` (`∀ b ∈ B, ⟨b, w₂⟩ < -33/100` [actual `-0.335054`], while `⟨G_{++}, w₂⟩ > -26/100` [actual `-0.251133`], margin `+0.08392`)!

### 4.3 `[WALL 9C]` Three-Layer Two-Crown Continuum Wall (Empirical Numerical Evidence, `|B| = 1820`)
Modifying Wall 9B's 12 crown guards (`c_a = 0.73, p_a ∈ {0.60, 0.605, 0.61}`) and adding a third guard layer (`6` balance-guards + `1536` basis-guards orthogonal to `h_j` and tilted away from `S_base[i]`) preserves strict safety (`min_safe = +0.009325`), `neg_frac = 50.1643% > 50.16%`, `Orig_max = 0.83376 < 1`, and true `Aff_max = 0.95401 < 1` (lifted `0.95419`). As floating-point numerical evidence for one `numpy.linalg.eigh` eigenbasis of `G_U`, **ALL `2 × 258 × 259 = 133,644` real continuum 1-step contact rays `±e + λ s` (`∀ λ ∈ ℝ`) give ZERO hits**! Yet the label-free Polar-Cone Climber exposes a genuinely guilty vector after **2 false-summit updates (3 queries)**!

---

## 5. `[ADVANCE 9B]` Paul's Active-Set Polar-Cone False-Summit Climber & `[FENCE 9]` Explicit `g > α` Unit-Vector Obstruction

### 5.1 Algorithm: Label-Free Active-Set Polar-Cone False-Summit Climber
Given an unlabeled unit-vector cloud `U` and a starting unit direction `h` (e.g., an SVD axis `±e`):
- Initialize active false-summit set `F₀ = ∅`, residual camera `w₀ = h`.
- At step `t = 0, 1, 2, ...`:
  1. Query the horizon peak `f_t = argmax_{u ∈ U} ⟨u, w_t⟩`.
  2. Perform the genuine negative-neighbor check: test whether `min_{u ∈ U} ⟨f_t, u⟩ < 0`. If YES, return `f_t` (**SUCCESS!** — total queries = `t + 1`, false-summit updates = `t`).
  3. Otherwise `f_t` is a **safe false summit**. Add it to the active set `F_{t+1} = F_t ∪ {f_t}`, compute the exact Euclidean projection `p_{t+1} = argmin_{p ∈ cone(F_{t+1})} ‖h - p‖₂²`, and set the next residual camera to the polar-cone projection `w_{t+1} = h - p_{t+1} = Π_{F_{t+1}^∘}(h)`.

### 5.2 Conditional Dimension-Free Trace-Length Bound (Formalized in `Track9.lean` Section 4)
Let `e₀, h` be orthogonal unit vectors, `g, α₊, α₋ > 0` with `g² < α₊ α₋`, `x̄₊ = g e₀ + α₊ h` and `x̄₋ = g e₀ - α₋ h ∈ conv(G)`, and `B` a cloud of unit vectors strictly positive against `G`. *(The Lean theorems bound the length `T` of every valid trace satisfying the stated hypotheses; they do not synthesize `h` or formalize the negative-neighbor classifier.)*

1. **Safe Cone Distance Floor (`cone_dist_lower_bound`):**
   Every safe `b ∈ B` obeys `⟨b, e₀⟩ > 0` and `α₋ ⟨b, h⟩ ≤ g ⟨b, e₀⟩`. Hence every `p ∈ cone(B)` satisfies `⟨p, e₀⟩ ≥ 0` and `α₋ ⟨p, h⟩ ≤ g ⟨p, e₀⟩`. Writing `x = ⟨h - p, e₀⟩ = -⟨p, e₀⟩ ≤ 0` and `y = ⟨h - p, h⟩ = 1 - ⟨p, h⟩`:
   - Bessel's inequality on `{e₀, h}` gives `x² + y² ≤ ‖h - p‖²`;
   - `α₋ y - g x = α₋ + (g ⟨p, e₀⟩ - α₋ ⟨p, h⟩) ≥ α₋ > 0`;
   - 2D Cauchy–Schwarz `(α₋ y - g x)² ≤ (g² + α₋²)(x² + y²)` yields:
     $$\|h - p\|_2^2 \;\ge\; \frac{\alpha_-^2}{g^2 + \alpha_-^2}.$$

2. **Guaranteed Positive Hidden Peak (`polar_cone_projection_exposes_hidden`):**
   Assuming cone-ray stationarity `∀ λ ≥ 0, ‖h - p_t‖² ≤ ‖h - λ p_t‖²`, we obtain `⟨w_t, p_t⟩ = 0`, hence `⟨h, w_t⟩ = ‖w_t‖²` and `‖w_t‖ ≥ α₋ / √(g² + α₋²)`.
   Set `t_* = α₊ / (g² + α₊²)`, so `‖h - t_* x̄₊‖ = g / √(g² + α₊²)`. By Cauchy–Schwarz:
   $$t_* \langle \bar x_+, w_t \rangle = \|w_t\|^2 - \langle h - t_* \bar x_+, w_t \rangle \ge \|w_t\| \!\left(\|w_t\| - \frac{g}{\sqrt{g^2 + \alpha_+^2}}\right).$$
   Since `g² < α₊ α₋ ⇔ α₋ / √(g² + α₋²) > g / √(g² + α₊²)`, we obtain a strictly positive universal lower bound:
   $$\max_{i \in \kappa} \langle G_i, w_t \rangle \;\ge\; \gamma_{\text{asym}} := \frac{g^2 + \alpha_+^2}{\alpha_+} \cdot \frac{\alpha_-}{\sqrt{g^2 + \alpha_-^2}} \!\left(\frac{\alpha_-}{\sqrt{g^2 + \alpha_-^2}} - \frac{g}{\sqrt{g^2 + \alpha_+^2}}\right) > 0.$$
   In the symmetric case `α₊ = α₋ = α > g`, this simplifies identically to
   $$\max_{i \in \kappa} \langle G_i, w_t \rangle \;\ge\; \alpha - g \;>\; 0!$$

3. **Strict Quadratic Descent & Finite Trace-Length Bound (`paul_polar_cone_climber_step_descent`, `paul_polar_cone_climber_finite_termination`):**
   If step `t < T` returns a safe unit false summit `f_t ∈ B` (`‖f_t‖ = 1`) beating all of `G`, then `⟨f_t, w_t⟩ ≥ γ > 0`. Under the projection-improvement hypothesis `‖w_{t+1}‖² ≤ ‖w_t - ⟨f_t, w_t⟩ f_t‖²`:
   $$\|w_{t+1}\|^2 \;\le\; \|w_t - \langle f_t, w_t \rangle f_t\|^2 = \|w_t\|^2 - \langle f_t, w_t \rangle^2 \le \|w_t\|^2 - \gamma^2.$$
   Telescoping from `‖w₀‖² = 1` down to `‖w_T‖² ≥ α₋² / (g² + α₋²)` proves that the number `T` of false-summit updates (prior to the final exposing query) obeys:
   $$T \;\le\; \frac{g^2}{(g^2 + \alpha_-^2)\,\gamma^2} \qquad\Bigl(\text{symmetric } \alpha > g:\; T \le \frac{g^2}{(g^2 + \alpha^2)(\alpha - g)^2}\Bigr). \quad \blacksquare$$

### 5.3 `[FENCE 9]` Explicit Unit-Vector Negative-Pair Cone Obstruction in the `g > α` Regime (`high_rank_cone_obstruction`)
- **Below the threshold (`g² < α₊ α₋`):** Every low-rank / `k`-simplex hidden cloud (`U = V` with negative pairwise dots `g² - r_g²/k < 0`) satisfies `α₊ α₋ = r_g²/k > g²`, so any valid trace starting from a direction `h` satisfying the convex-hull condition terminates in bounded dimension-free steps (verified in Python with the label-free climber on Astra Test 9 in 1 update / 2 queries, Wall 9B in 2 updates / 3 queries, Wall 9C in 2 updates / 3 queries, and a strictly-safe 15D Hadamard Simplex in 1 update / 2 queries).
- **Explicit obstruction in the `g > α` regime:** High-rank multi-MUB / Kerdock ensembles (Track 4 Wall 1) sit in the `g > α` regime (`g ~ r_g / k^{1/4} ≫ r_g / √k ~ α`). In `ℝ⁴`, at `g = 3/10 > α = 12/100` (`r = √(2239/2500)`), the **unit** hidden pair `G_± = g e₀ ± α h ± r u` and **unit** guard pair `b^± = (45/100) e₀ ± (65/100) h + √(3/8) z` satisfy:
  - `‖G_±‖² = 1` and `⟨G_+, G_-⟩ = -41/50 = -0.82 < 0` (**genuine unit-vector negative pair**),
  - `‖b^±‖² = 1`, `⟨b^+, b^-⟩ = +155/1000 > 0` (strictly mutually safe), and `min⟨b^±, G_±⟩ = +57/1000 > 0` (strictly safe against `G`),
  - Exact **full-cone** KKT optimality of `w_proj = h - (65/100) b^+ = Π_{cone(b^+, b^-)^∘}(h)`: `⟨b^+, w_proj⟩ = 0` and `⟨b^-, w_proj⟩ = -3003/4000 = -0.75075 < 0`, certifying `‖w_proj‖² ≤ ‖h - (c₁ b^+ + c₂ b^-)‖²` for **ALL `c₁, c₂ ≥ 0`**,
  - `‖w_proj‖² = 5775/10000 < 25/29 = g² / (g² + α²)`,
  - **BOTH unit hidden vectors score strictly negative:** `⟨G_+, w_proj⟩ = -369/20000 = -0.01845 < 0` and `⟨G_-, w_proj⟩ = -3141/20000 = -0.15705 < 0`!
  In Python, the exact same label-free Polar-Cone Climber stalls immediately (`exposed=False`) after adding `b^+`. *(Note: this certifies an explicit unit-vector negative-pair obstruction in the `g > α` regime rather than a universal impossibility theorem for every `g > α` instance or at equality `g = α`.)*
