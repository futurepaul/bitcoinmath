# Track 9 Executive Brief: "Two Layers of Decoys, Then Tilt" & Paul's False-Summit Mountain-Climbing Camera

**Files:**
- Lean 4 formalization: [Track9.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track9.lean)
- Lean status & axiom audit: [TRACK9_LEAN_STATUS.md](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK9_LEAN_STATUS.md)
- Full mathematical proof draft: [PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track9_false_summit_cameras/PROOF_DRAFT.md)
- Reproducible Python eraser (`~2.9s`): [track9_reproducible_eraser.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track9_false_summit_cameras/track9_reproducible_eraser.py)

---

## Direct Answer to Paul's False-Summit Question

> *"Can a decoy post be tall enough to block a sloping view and still short enough to stay inside the surveyor's ellipsoid?"*

**It depends on whether the surveyor's ellipsoid has a single vertical pole contact — and whether the camera stops after ONE tilt or keeps climbing!**

1. **Single-Pole Ellipsoid (Astra Test 9): NO — not even OUTSIDE the ellipsoid (`[ADVANCE 9A]`).**
   Safety against the hidden cloud `G` alone forces every safe point `b` into the strict angular cone `⟨b, e₀⟩ > 0` and `⟨b, h⟩ < (g / α₋) ⟨b, e₀⟩`. Whenever `g² < α₊ α₋`, the admissible tilt interval `[g / α₋, α₊ / g)` is nonempty, and for **every** `λ ∈ [g / α₋, α₊ / g)` the pole-tilted camera `h - λ e₀` strictly beats ALL safe points everywhere in `ℝ^D` (`⟨b, h - λ e₀⟩ < 0 < α₊ - λ g ≤ max_G ⟨x, h - λ e₀⟩`), regardless of any MVEE. In particular, the unit pole tilt `λ = 1` (`h - e₀`) works whenever `α₋ ≥ g` and `α₊ > g` (which holds for every symmetric negative hidden cloud `α₊ = α₋ = α > g`, including Astra Test 9).

2. **Split-Pole ("Two-Crown") Ellipsoid: YES against EVERY 1-step contact tilt (`[WALL 9B]` & `[WALL 9C]`).**
   Replacing the north pole `(1, 0)` with a symmetric Two-Crown `T_± = (c_hi, ±r_hi, 0)` in `ℝ^{258}` removes `e₀` from the ellipsoid's contact list. Safe crown-guard posts stay strictly inside **BOTH** the exact Origin-MVEE (`< 0.84`) and the exact Affine-MVEE (`< 0.95`, certified volume-optimal over all translated ellipsoids `{x : (x - c)ᵀ A (x - c) ≤ 1}` in `ℝ^{258}`) while blocking:
   - ALL negated contacts `-c`, ALL SVD axes, ALL real mean tilts `±e + t μ`, **AND ALL 1-step contact tilts `±e + λ c` (`λ ∈ {-1, 0, 1}` across EVERY orthonormal eigenbasis — `[WALL 9B]`, Lean-verified!)**;
   - Modifying the crown guards (`c_a = 0.73, p_a ∈ {0.60, 0.605, 0.61}`) and adding a third layer of base-contact guards (`|B| = 1,820`, `neg_frac = 50.1643%`), floating-point numerical evidence on one `numpy.linalg.eigh` eigenbasis yields **ZERO hits** across **ALL 133,644 real continuum 1-step contact rays `±e + λ c` (`∀ λ ∈ ℝ`)** (`[WALL 9C]`, Python-verified!).

3. **Paul's Iterative False-Summit Ridge Climber: Conditional Dimension-Free Trace-Length Bound whenever `g² < α₊ α₋` (`[ADVANCE 9B]`).**
   Define **Paul's Active-Set Polar-Cone False-Summit Climber**: starting at `w₀ = h` (`F₀ = ∅`), at step `t` query `f_t = argmax_{u ∈ U} ⟨u, w_t⟩` and check whether `f_t` has a negative neighbor in `U` (`min_{u ∈ U} ⟨f_t, u⟩ < 0`, label-free); if not, `f_t ∈ B` is a safe false summit, so set `F_{t+1} = F_t ∪ {f_t}` and aim the next camera along `w_{t+1} = h - Π_{cone(F_{t+1})}(h) = Π_{F_{t+1}^∘}(h)`.
   - **Conditional trace-length bound (`paul_polar_cone_climber_finite_termination`):** Given a unit seed `h`, orthogonal unit `e₀`, `g² < α₊ α₋`, convex-hull witnesses `g e₀ + α₊ h, g e₀ - α₋ h ∈ conv(G)`, unit safe vectors `B` strictly positive against `G`, cone-ray stationarity through step `T`, and the projection-improvement condition at each false-summit step `t < T`, the number `T` of false-summit updates prior to the final exposing query obeys (independent of ambient dimension `D`, decoy layers, crown size `k`, or MVEE geometry):
     $$T \;\le\; \frac{g^2}{(g^2 + \alpha_-^2)\,\gamma^2} \quad\Bigl(\text{symmetric } \alpha_+ = \alpha_- = \alpha > g:\; T \le \frac{g^2}{(g^2 + \alpha^2)(\alpha - g)^2}\Bigr).$$
     *(Lean proves this bound on every valid trace; it does not synthesize `h` or implement the negative-neighbor classifier itself.)*
   - In the label-free Python verifier (checking `min_j ⟨u_peak, u_j⟩ < 0` with zero peeking at `B`/`G` labels), it exposes a genuinely guilty vector after **1 false-summit update (2 queries)** on Astra Test 9 and the strictly-safe 15D Hadamard Simplex, and after **2 false-summit updates (3 queries)** on Wall 9B and Wall 9C (`|B| = 1,820`).

---

## Summary of Certified Walls, Advances, and the Sharpest Remaining Fence

| Label | Status | Summary |
| :--- | :--- | :--- |
| **`[WALL 9A]`** | **Lean 4 Verified** (`Track9.lean` Sec. 1) | Exact rational certification of Astra Test 9 (`d = 64, ℝ^{65}`): `12,000,000 / 23,736,384 = 50.5553%` (`> 50.55%`) negative pairs, `min_safe > 0.014`, exact Origin-MVEE `< 0.93`, exact volume-optimal Affine-MVEE `< 0.94`, **0 hits on SVD + ALL real mean tilts across EVERY eigenbasis**, yet pole tilt `h₀ - e₀` exposes `G`. |
| **`[ADVANCE 9A]`** | **Lean 4 Verified** (`Track9.lean` Sec. 2) | `vertical_pole_unshieldable` & `multi_crown_pole_recovery`: when `g² < α₊ α₋`, NO safe decoy anywhere in `ℝ^D` can block `h - λ e₀` for any `λ ∈ [g/α₋, α₊/g)` (`λ = 1` when `α₋ ≥ g` and `α₊ > g`), and averaging any `k`-crown recovers `e₀`. |
| **`[WALL 9B]`** | **Lean 4 Verified** (`Track9.lean` Sec. 3) | **NEW STRONGER WALL** (18-Guard Two-Crown Wall, `d = 256, ℝ^{258}`): exact rational conic Origin-MVEE (`259` contacts hit `1` identically, non-shell `< 0.84`), exact volume-optimal Affine-MVEE (`< 0.95`), `4,800,000,000 / 96,277² = 51.7841%` (`> 51.78%`) negative pairs, `min_safe > 0.009`, **breaks ALL `-c`, SVD, ALL real mean tilts, AND ALL 1-step contact tilts `±e + λ c` (`λ ∈ {-1, 0, 1}`) across EVERY eigenbasis** — yet broken by 2-step crown tilt `h₀ - T_+ - T_-` (`G > -0.26` vs. `B < -0.33`) and label-free Polar-Cone Climber (2 updates / 3 queries). |
| **`[WALL 9C]`** | **Python Numerical Evidence** (`~2.9s`, single `eigh` basis) | Three-Layer Two-Crown Continuum Wall (`|B| = 1,820`, `neg_frac = 50.1643% > 50.16%`, `Orig < 0.84`, `Aff < 0.96`; modifies Wall 9B crown guards from `c_a=0.72` to `c_a=0.73`): **0 hits across ALL 133,644 continuum 1-step contact rays `±e + λ c` (`∀ λ ∈ ℝ`)** on one `numpy.linalg.eigh` eigenbasis — yet label-free Polar-Cone Climber exposes `G` after 2 updates (3 queries). |
| **`[ADVANCE 9B]`** | **Lean 4 Verified** (`Track9.lean` Sec. 4) | **Conditional Trace-Length Theorem for Paul's Polar-Cone Climber:** Given unit `h ⊥ e₀`, `g² < α₊ α₋`, convex-hull witnesses, strict `B`–`G` safety, unit `B`, ray stationarity, and projection-improvement updates, every false-summit trace has length `T ≤ g² / ((g² + α₋²) γ²)` (`g² / ((g² + α²)(α - g)²)` when symmetric), independent of dimension, decoy layers, crown size, or MVEE! |
| **`[FENCE 9]`** | **Lean 4 Verified** (`Track9.lean` Sec. 4) | **Explicit Unit-Vector Negative-Pair Cone Obstruction in the `g > α` Regime:** In `ℝ⁴` at `g = 3/10 > α = 12/100`, unit guilty vectors `G_± = g e₀ ± α h ± √(2239/2500) u` (`‖G_±‖² = 1`, `⟨G_+, G_-⟩ = -41/50 = -0.82 < 0`) and safe unit guards `b^± = 0.45 e₀ ± 0.65 h + √(3/8) z` (`⟨b^+, b^-⟩ = +0.155 > 0`, `min⟨b, G⟩ = +0.057 > 0`) satisfy full-cone KKT & global optimality of `w_proj = h - 0.65 b^+ = Π_{cone(b^+, b^-)^∘}(h)` (`⟨b^+, w_proj⟩ = 0`, `⟨b^-, w_proj⟩ = -3003/4000 < 0`), yet **both** unit hidden points score strictly negative (`⟨G_+, w_proj⟩ = -369/20000 < 0`, `⟨G_-, w_proj⟩ = -3141/20000 < 0`), stalling the climber! |
