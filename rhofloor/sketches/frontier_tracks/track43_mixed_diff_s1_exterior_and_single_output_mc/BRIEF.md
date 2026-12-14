# Track 43 Brief: Degree-Limit Mixed-Difference Bivector Engine, Universal `s = 1` Exterior Dichotomy, Multi-Output `MC, B₂ NL ≥ D + m` Strictly Past Track 38, and Sharpness Rim Walls 43A–43C

## 1. Mission & Scientific Positioning

Track 43 targets **100% non-natural, unrestricted arbitrary-depth Boolean circuit lower bounds** (multiplicative complexity `MC` over `{AND, XOR, 1}` and full 16-gate `B₂` nonlinear gate count `B₂ NL`) along two fundamental barriers left open by Boyar–Find (2018) and Track 38:

1. **Beyond Top-Degree Pure-Blade Blindness (`s = 0`, `MC = D - 1`):**
   Track 38 (`BeyondDegreeCore.lean`) proved that every `(D - 1)`-AND circuit reaching algebraic degree `D` has a decomposable top-degree `D`-blade `Ω = ℓ_0 ∧ ⋯ ∧ ℓ_{D-1}`, yielding 3-term Plücker and Hodge-dual `rank ≤ 2` obstructions (`MC, B₂ NL ≥ D + r - 1`, `+1` past Boyar–Find's `D + r - 2`). However, any target whose top degree-`D` homogeneous component is ALREADY a single pure `D`-blade `x_0 ⋯ x_{D-1}` is completely invisible to top-degree exterior invariants.
2. **Breaking Strictly Past `D + r - 1` (`s = 1` Spare Gate, `MC, B₂ NL ≥ D + r`) & Probing the Single-Output `MC(f_n) ≥ n` Barrier:**
   When a multi-output `m`-bit degree-`D` function is allowed `D + m - 1` AND gates (`+1` spare gate past Track 38), prefix extraction still isolates a nonzero output combination `H_c` computed by a **`D`-AND (`s = 1`) single-output circuit**. Prior to Track 43, no universal algebraic obstruction existed for `D`-AND circuits computing degree-`≤ D` functions — nor was it known whether `s = 1` Hodge-dual obstructions in `Λ^{N-2}` or top-3-layer degree-`n` invariants could crack the famous single-output `MC(f_n) ≥ n` barrier (open since Schnorr 1989 / Boyar–Peralta–Pochuev 2000).

Track 43 resolves these questions unconditionally in **pure Mathlib4 Lean 4.36.0** (`5` modular files, `8,185` total lines, every file `< 2,700` lines, ZERO heavy Era-2 imports, ZERO forbidden tokens, default `200000` heartbeats, `0` warnings under `-DwarningAsError=true`, and **175/175** public declarations verified strictly on `[propext, Classical.choice, Quot.sound]`).

---

## 2. Headline Results (Flagships 1–8 & Rim Walls 43A–43C)

### Front A — Degree-Limit Mixed-Difference & Bivector-Contraction Engine (`MixedDiffEngine.lean`, `PureBladeFamilies.lean`)

1. **Flagship 1 — Universal Mixed-Difference & Bivector-Contraction Theorem (`mcCircuit_mixed_diff_bivector`, `b2Circuit_mixed_diff_bivector`):**
   Inspired by the sign-erasure / mixed-bivector contraction phenomenon (`cave-math/geometry/sign/README.md`), we prove unconditionally by first-gate peeling + `𝔽₂` Gaussian row-reduction (`exists_rowReduce_biv`) that for EVERY `D ≥ 1` and EVERY unrestricted `(D - 1)`-AND (`B₂` `≤ D - 1` nonlinear-gate) circuit computing `H` of exact algebraic degree `D`, there exist `D` linear forms `L : Fin D → Fin N → 𝔽₂` and a bivector map `β : (Fin N → Bool) → Λ²(𝔽₂^D)` such that:
   - **Top pure blade:** `H + ∏_{i < D} L_i ∈ PolyLe N (D - 1)`;
   - **First mixed difference (`deg D - 2`):** for every `u` annihilating all `L_i` (`Annihilates L u`),
     `Δ_u H ≡ contractBiv2 L (β u) (mod deg < D - 2)`;
   - **Double mixed difference (`deg D - 4`):** for every `u, v` annihilating all `L_i`,
     `Δ_u Δ_v H ≡ contractBiv4 L (β u) (β v) (mod deg < D - 4)` (contraction by `β(u) ∧ β(v)`);
   - **Bivector-space dimension cap (`D ≥ 3`):** `dim ℬ(H) = dim span {β(u) : Annihilates L u} ≤ D - 2` (sharply beating the naive `C(D, 2)` bound!).

2. **Flagship 2 — Exact Pure-`D`-Blade Single-Output `MC = B₂ NL = D` via Double Contraction (`pureBladeTarget_mc_ge`, `_b2_nl_ge`, `_mc_le`):**
   For EVERY `D ≥ 4` on `N = D + 2` variables,
   `f_D(x_0,…,x_{D-1}, y_0, y_1) = x_0⋯x_{D-1} ⊕ y_0 · x_2⋯x_{D-1} ⊕ y_1 · x_0 x_1 x_4⋯x_{D-1}`
   has top degree-`D` homogeneous part EQUAL to the single pure `D`-blade `x_0⋯x_{D-1}` (100% invisible to Track 38's top-degree Plücker/Hodge invariants!). Its annihilated derivatives recover `β(y_0) = e_0 ∧ e_1` and `β(y_1) = e_2 ∧ e_3`, whose double contraction `β(y_0) ∧ β(y_1)` predicts a nonzero `x_4⋯x_{D-1}` coefficient in `Δ_{y_0} Δ_{y_1} f_D`, whereas literally `Δ_{y_0} Δ_{y_1} f_D = 0`. Paired with an explicit `D`-AND witness circuit, this proves **EXACT `MC(f_D) = B₂ NL(f_D) = D`** for all `D ≥ 4`.

3. **Flagship 3 — Zero-Double-Contraction Pure-`D`-Blade `MC, B₂ NL ≥ D` via `dim ℬ ≤ D - 2` (`bivDimTarget_mc_ge`, `_b2_nl_ge`, `bivDimTarget3_mc_le`):**
   For EVERY `D ≥ 3` on `N = 2D - 1` variables,
   `g_D(x_0,…,x_{D-1}, y_0,…,y_{D-2}) = x_0⋯x_{D-1} ⊕ ∑_{j=0}^{D-2} y_j · ∏_{k ≠ 0, j+1} x_k`
   is a pure `D`-blade whose bivectors `β(y_j) = e_0 ∧ e_{j+1}` ALL share index `0`, so ALL double contractions `β(y_i) ∧ β(y_j)` vanish identically! Nevertheless, the `D - 1` bivectors are linearly independent, violating `dim ℬ ≤ D - 2` and forcing **`MC(g_D), B₂ NL(g_D) ≥ D`** for all `D ≥ 3`, with an explicit matching `3`-AND witness at `D = 3, N = 5` (**exact `MC = B₂ NL = 3`**).

---

### Front B — Universal `s = 1` Spare-Gate Exterior Dichotomy & Multi-Output `MC, B₂ NL ≥ D + m` (`SpareGateDichotomy.lean`, `GaloisHodgeDet3.lean`)

4. **Flagship 4 — Universal `s = 1` Exterior Dichotomy (`mcCircuit_s1_exterior_dichotomy`, `b2Circuit_s1_exterior_dichotomy`):**
   For EVERY `N ≥ 1`, `D ≥ 2`, and EVERY unrestricted `D`-AND (`B₂` `≤ D` nonlinear-gate) circuit computing `H ∈ PolyLe N D`, AT LEAST ONE structural degeneracy MUST hold:
   - **Branch 1 (Linear Divisor):** `∃ 0 ≠ ℓ ∈ (𝔽₂^N)^*` such that `ℓ · H ∈ PolyLe N D` (equivalently `ℓ ∧ top_D(H) = 0`); OR
   - **Branch 2 (Low Essential Dimension):** `∃` subspace `W ≤ 𝔽₂^N` of codimension `≤ D + 2` (`N ≤ dim W + (D + 2)`) such that `∀ u ∈ W, Δ_u H ∈ PolyLe N (D - 2)` (equivalently `top_D(H)` depends on at most `D + 2` linear coordinates).

   Proof engine: Peel the first gate `g_0 = q_0 · q_1` into `H = F_0 + g_0 · B` (`F_0, B` computed by `D - 1` gates on `N` variables, `deg(F_0) ≤ D`, `deg(B) ≤ D - 1`, and `g_0 · B` cancels at degree `D + 1` via `exists_row_linDep_of_linProd_mem_polyLe`!). When `top_D(F_0)` is nonzero, Track 38's `D`-blade gives `D` linear forms plus the `2` forms of `g_0`, bounding essential dimension by `≤ D + 2`; when `g_0 · B` reaches degree `D + 1`, the `(D + 1)`-blade dependence forces either `q_0` or `q_1` to kill `top_D(H)` (Branch 1) or `top_D(H)` to factor through the `D + 2` linear forms (Branch 2).

5. **Flagship 5 — Universal Multi-Output `MC, B₂ NL ≥ D + m` Theorem (`mc_ge_add_of_s1_obstruction`, `b2_nl_ge_add_of_s1_obstruction`):**
   If every output of `f : 𝔽₂^N → 𝔽₂^m` (`m ≥ 1, D ≥ 2`) has degree `≤ D` and every nonzero `𝔽₂`-combination `H_c = ∑_j c_j f_j` violates both Branch 1 (no nonzero linear divisor) and Branch 2 (essential dimension `≥ D + 3`), then EVERY unrestricted `MCCircuit` and `B2Circuit` computing `f` requires:
   $$\mathrm{MC}(f),\; \mathrm{B_2\text{-}NL}(f) \;\ge\; D + m$$
   — strictly **`+2` past Boyar–Find's `D + m - 2`** and strictly **`+1` past Track 38's `D + m - 1`**!

6. **Flagship 6 — Minimal-Variable Single-Output `N = D + 3` Family (`s1SingleTarget_mc_ge`, `_b2_nl_ge`, `s1SingleTarget3_mc_le`):**
   For EVERY `D ≥ 3` on minimal `N = D + 3` variables, the explicit homogeneous degree-`D` polynomial
   `H_D(x) = m_{univ \ {0,1,2}} + m_{univ \ {3,4,5}} + ∑_{t < D - 3} m_{univ \ {2, t+5, t+6}}`
   (literally `x_3 x_4 x_5 + x_0 x_1 x_2` at `D = 3, N = 6`) has ZERO linear divisors and full essential dimension `D + 3`, forcing **`MC, B₂ NL ≥ D + 1`** (`+2` past Schnorr's degree bound `D - 1`), with an exact `4`-AND witness at `D = 3, N = 6` (**exact `MC = B₂ NL = 4`**).

7. **Flagship 7 — Explicit Multi-Output `MC, B₂ NL ≥ D + r` Family (`s1MultiDisjointTarget_mc_ge`, `_b2_nl_ge`):**
   Applying `s1SingleTarget D` independently across `r` disjoint `(D + 3)`-variable blocks gives an explicit `r`-output degree-`D` family for EVERY `D ≥ 3, r ≥ 1` on `N = r(D + 3)` variables requiring **`MC, B₂ NL ≥ D + r`**.

8. **Flagship 8 — Minimal-Shared-Variable `GF(2^m)` Hodge-Dual Family on `N = 3m = D + 3` (`galoisHodgeDet3Target_mc_ge`, `_b2_nl_ge`):**
   For EVERY `m ≥ 2`, taking the `m` outputs to be the degree-`(3m - 3)` Hodge duals `★(x · y · z)_j` of trilinear field multiplication in `GaloisField 2 m` on **minimal shared `N = 3m = D + 3` variables** yields an explicit `m`-output family where EVERY nonzero linear combination `H_c` has zero linear divisors and full essential dimension `3m = D + 3` (proved cleanly via `GF(2^m)` multiplicative inverses!), forcing:
   $$\mathrm{MC},\; \mathrm{B_2\text{-}NL} \;\ge\; 4m - 3 \;=\; D + m \;=\; \tfrac{4}{3} N - 3$$
   (`+2` past Boyar–Find `4m - 5`, `+1` past Track 38 `4m - 4`, on the minimal possible shared input dimension `N = D + 3`!).

---

### Front C — Constructive Sharpness Rim Walls 43A–43C (`GaloisHodgeDet3.lean`)

Our falsification-first protocol uncovered three exact constructive obstructions that seal off natural over-extensions and map the exact boundary of the still-open single-output `MC(f_n) ≥ n` barrier:

- **Rim Wall 43A (`rimWall43A_lambda_N_sub_2_full_rank`):** For EVERY `k ≥ 2` (`N = 2k, D = 2k - 2`), the explicit **`(2k - 2)`-AND (`s = 1`)** circuit `∏_{j=0}^{k-2} (u_j ⊕ u_{k-1})` (where `u_j = x_{2j} x_{2j+1}`) has degree `≤ 2k - 2` AND its top degree-`(2k - 2)` part has Hodge dual `∑_{j=0}^{k-1} e_{2j} ∧ e_{2j+1}` of **FULL symplectic rank `2k = N`**! Thus `s = 1` CANNOT obstruct `Λ^{N-2}`, proving that the `N ≥ D + 3` requirement in Flagships 4, 6, and 8 is **100% sharp**!
- **Rim Wall 43B (`rimWall43B_deg_n_top3_layers_full_rank`):** For EVERY `k ≥ 1` (`N = 2k`), the explicit **`(2k - 1)`-AND (`n - 1`)** circuit `∏_{j=0}^{k-1} (1 ⊕ x_{2j} x_{2j+1})` simultaneously achieves: (i) full degree-`2k` monomial `x_0⋯x_{2k-1}`, (ii) identically ZERO degree-`(2k - 1)` layer, AND (iii) FULL symplectic rank `2k = N` at degree `2k - 2`! Consequently, NO obstruction inspecting only the top three ANF layers (`n, n - 1, n - 2`) can break the single-output `MC(f_n) ≥ n` barrier for degree-`n` functions — any genuine attack MUST reach degree `≤ n - 3` (or non-top-degree `D ≤ n - 3` with `s ≥ 2` spare gates!).
- **Rim Wall 43C (`rimWall43C_bivector_dim_3_at_D5`):** An explicit 4-AND non-tree circuit on `N = 8` variables at `D = 5` (`g_0 = x_0 x_1`, `g_1 = (g_0 ⊕ y_0 ⊕ x_2) x_3`, `g_2 = (g_0 ⊕ y_0 ⊕ x_4) x_2`, `g_3 = (g_1 ⊕ y_1)(g_2 ⊕ y_2)`) achieves the pure `5`-blade `x_0⋯x_4` and produces the exact `3 × 3` identity matrix of annihilated derivatives on `{2,3,4}, {0,1,2}, {0,1,3}`, witnessing `dim ℬ = 3 = D - 2 > ⌊5/2⌋ = 2`. This falsifies any stronger `⌊D/2⌋` conjecture and proves that the `dim ℬ ≤ D - 2` bound in Flagship 1 is **exact and tight**!

---

## 3. Honest Scope Boundaries & Remaining Open Problems

1. **The single-output `MC(f_n) ≥ n` barrier remains OPEN:**
   Track 43 does **NOT** prove `MC(f_n) ≥ n` for an explicit infinite family of single-output Boolean functions `f_n : 𝔽₂^n → 𝔽₂`. Both of our single-output infinite families achieve `N - 2` (`pureBladeTarget`: exact `MC = D = N - 2` at `N = D + 2`; `s1SingleTarget`: `MC ≥ D + 1 = N - 2` at `N = D + 3`, `+2` past Schnorr's `D - 1`). Rim Walls 43A and 43B prove rigorously why `s = 1` on `Λ^{N-2}` and top-3-layer degree-`n` invariants cannot cross `n - 1 → n`: doing so will require either an `s ≥ 2` exterior dichotomy (`N ≥ D + 4` or `D = n - 3` at `MC = n - 1`) or degree-`≤ n - 3` structural rigidity for `(n - 1)`-gate degree-`n` circuits.
2. **Sharpness of `s = 1` essential-dimension cap `D + 2`:**
   Flagship 4 proves every `D`-AND degree-`≤ D` circuit has either a linear divisor or essential dimension `≤ D + 2`, and `verify_track43.py` exhibits an explicit `4`-AND degree-`4` circuit on `N = 7` variables (`D = 4, D + 2 = 6`) with zero linear divisors and essential dimension literally equal to `6 = D + 2` (confirming Branch 2 cannot be dropped or tightened below `D + 2`).
3. **General `s ≥ 2` spare-gate dichotomies & concrete cryptographic `s = 1` records:**
   Extending Flagship 4 to `s = 2` (`(D + 1)`-AND circuits, targeting `MC ≥ D + m + 1`) and instantiating Flagship 5 on literal modular multiplication (`p = 253, 509`, `secp256k1`, `NIST P-521`, where `N = D + 3` requires a codimension-3 face tensor rather than Track 38's codimension-2 cross-matrix) are natural next tracks.

## 4. Architecture & Verification

- **Lean 4 Modules (`rhofloor/RhoFloor/Frontier/`):**
  - `Track43/MixedDiffEngine.lean` (`2,686` L) — Flagship 1 (`mcProgram_mixed_diff_bivector`, `mcCircuit_mixed_diff_bivector`, `b2Circuit_mixed_diff_bivector`).
  - `Track43/PureBladeFamilies.lean` (`1,402` L) — Gaussian reduction to identity (`exists_biv_to_identity`), Flagship 2 (`pureBladeTarget`), Flagship 3 (`bivDimTarget`).
  - `Track43/SpareGateDichotomy.lean` (`2,192` L) — Flagship 4 (`mcCircuit_s1_exterior_dichotomy`, `b2Circuit_s1_exterior_dichotomy`), Flagship 5 (`mc_ge_add_of_s1_obstruction`, `b2_nl_ge_add_of_s1_obstruction`), Flagship 6 (`s1SingleTarget`), Flagship 7 (`s1MultiDisjointTarget`).
  - `Track43/GaloisHodgeDet3.lean` (`1,772` L) — Flagship 8 (`galoisHodgeDet3Target`) and Rim Walls 43A, 43B, 43C.
  - `Track43.lean` (`133` L) — Public umbrella + zero-hypothesis `track43_master_capstone`.
- **Independent Verifier:** `verify_track43.py` (`563` L) — passes `taskset -c 7 python3 -W error -B` with exit code `0` and `0` failures across randomized circuit stress tests, exact witnesses, all nonzero `c` on `GF(2^m)` (`m = 2, 3, 4`), Rim Walls 43A–43C, and negative controls.
- **Attribution:** Schnorr (1989) & Boyar–Peralta–Pochuev (2000) for the `MC ≥ deg - 1` degree bound; Boyar–Find (2018, *TCS* 720:36–46, §3.1 Theorem 5) for the `D + r - 2` filtration; Çalık–Turan–Peralta (2019) for the exhaustive `n = 6`, `MC = 6` classification; Track 38 (`BeyondDegreeCore.lean`) for `MCCircuit`/`B2Circuit`, `faceSum`, `PolyLe`, `D`-blade decomposability, and full-`B₂` transfer; and `cave-math/geometry/sign/README.md` for the mixed-difference bivector-contraction insight inspiring Flagship 1.
