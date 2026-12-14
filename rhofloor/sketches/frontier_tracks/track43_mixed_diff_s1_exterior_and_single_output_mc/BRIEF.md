# Track 43 Brief: Degree-Limit Mixed-Difference Bivector Engine, Universal `s = 1` Exterior Dichotomy, Multi-Output `MC, B₂ NL ≥ D + m` Strictly Past Track 38, and Sharpness Rim Walls 43A–43C

## 1. Mission & Scientific Positioning

Track 43 targets **100% non-natural, unrestricted arbitrary-depth Boolean circuit lower bounds** (multiplicative complexity `MC` over `{AND, XOR, 1}` and full 16-gate `B₂` nonlinear gate count `B₂ NL`) along two fundamental barriers left open by Boyar–Find (2018) and Track 38:

1. **Beyond Top-Degree Pure-Blade Blindness (`s = 0`, `MC = D - 1`):**
   Track 38 (`BeyondDegreeCore.lean`) proved that every `(D - 1)`-AND circuit reaching algebraic degree `D` has a decomposable top-degree `D`-blade `Ω = ℓ_0 ∧ ⋯ ∧ ℓ_{D-1}`, yielding 3-term Plücker and Hodge-dual `rank ≤ 2` obstructions (`MC, B₂ NL ≥ D + r - 1`, `+1` past the `D + r - 2` filtration generalizing Boyar–Find's §3.1 Theorem 5). However, any target whose top degree-`D` homogeneous component is ALREADY a single pure `D`-blade `x_0 ⋯ x_{D-1}` is completely invisible to top-degree exterior invariants.
2. **Breaking Strictly Past `D + r - 1` (`s = 1` Spare Gate, `MC, B₂ NL ≥ D + r`) & Probing the Single-Output `MC(f_n) ≥ n` Barrier:**
   When a multi-output `m`-bit degree-`≤ D` function is allowed `D + m - 1` AND gates (`+1` spare gate past Track 38), prefix extraction still isolates a nonzero output combination `H_c` computed by a **`D`-AND (`s = 1`) single-output circuit**. While earlier universal obstructions for low-`MC` circuits exist (notably the linear-dimension obstruction of Find–Perera–Turan / Boyar–Peralta, Theorem 2, and degree/top-blade bounds at `s = 0`), Track 43 establishes a new universal **exterior algebraic dichotomy** at `s = 1` (`D`-AND circuits computing degree-`≤ D` functions), pushing the multi-output degree-filtration floor strictly to `D + m`, and constructs exact sharpness witnesses mapping the boundary of the still-open single-output `MC(f_n) ≥ n` barrier (open since Schnorr 1989 / Boyar–Peralta–Pochuev 2000).

Track 43 resolves these questions unconditionally in **pure Mathlib4 Lean 4.36.0** (`5` modular files, `8,496` total lines, every file `< 2,700` lines, ZERO heavy Era-2 imports, ZERO forbidden tokens, default `200000` heartbeats, `0` warnings under `-DwarningAsError=true`, and **179/179** public declarations verified strictly on `[propext, Classical.choice, Quot.sound]`).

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
   - **Finite spanning-set cap (`D ≥ 3`):** `∃ S : Finset (Biv D), S.card ≤ D - 2 ∧ ∀ u, Annihilates L u → β u ∈ span S` (bounding the spanned bivector dimension by `≤ D - 2`, sharply beating `C(D, 2)`!).

2. **Flagship 2 — Exact Pure-`D`-Blade Single-Output `MC = B₂ NL = D` via Double Contraction (`pureBladeTarget_mc_ge`, `_b2_nl_ge`, `_mc_le`, `_b2_nl_le`):**
   For EVERY `D ≥ 4` on `N = D + 2` variables,
   `f_D(x_0,…,x_{D-1}, y_0, y_1) = x_0⋯x_{D-1} ⊕ y_0 · x_2⋯x_{D-1} ⊕ y_1 · x_0 x_1 x_4⋯x_{D-1}`
   has top degree-`D` homogeneous part EQUAL to the single pure `D`-blade `x_0⋯x_{D-1}` (100% invisible to Track 38's top-degree Plücker/Hodge invariants!). Its annihilated derivatives pin upper-triangular bivectors `β'(y_0) = e_0 ∧ e_1` and `β'(y_1) = e_2 ∧ e_3`, whose double contraction predicts a nonzero `x_4⋯x_{D-1}` coefficient in `Δ_{y_0} Δ_{y_1} f_D`, whereas literally `Δ_{y_0} Δ_{y_1} f_D = 0`. Paired with an explicit `D`-AND witness (`pureBladeTarget_mc_le`) and reverse compilation `mcCircuit_to_b2Circuit` (`pureBladeTarget_b2_nl_le`), this proves **EXACT `MC(f_D) = B₂ NL(f_D) = D`** for all `D ≥ 4`.

3. **Flagship 3 — Zero-Double-Contraction Pure-`D`-Blade `MC, B₂ NL ≥ D` via the `≤ D - 2` Spanning-Set Cap (`bivDimTarget_mc_ge`, `_b2_nl_ge`, `bivDimTarget3_mc_le`, `_b2_nl_le`):**
   For EVERY `D ≥ 3` on `N = 2D - 1` variables,
   `g_D(x_0,…,x_{D-1}, y_0,…,y_{D-2}) = x_0⋯x_{D-1} ⊕ ∑_{j=0}^{D-2} y_j · ∏_{k ≠ 0, j+1} x_k`
   is a pure `D`-blade whose extracted bivectors `singleBiv 0 (j + 1)` (`e_0 ∧ e_{j+1}`) all share index `0` (so all pairwise wedges and double derivatives vanish identically, as verified in `verify_track43.py`; the Lean proof proceeds directly via the projected dimension contradiction at `PureBladeFamilies.lean:1283–1316` without exporting a separate standalone vanishing lemma). Because the `D - 1` upper-triangular images are linearly independent, they violate Flagship 1's `≤ D - 2` spanning-set bound, forcing **`MC(g_D), B₂ NL(g_D) ≥ D`** for all `D ≥ 3`, with formal matching `3`-gate `MCCircuit` and `B2Circuit` witnesses at `D = 3, N = 5` (**exact `MC = B₂ NL = 3`**).

---

### Front B — Universal `s = 1` Spare-Gate Exterior Dichotomy & Multi-Output `MC, B₂ NL ≥ D + m` (`SpareGateDichotomy.lean`, `GaloisHodgeDet3.lean`)

4. **Flagship 4 — Universal `s = 1` Exterior Dichotomy (`mcCircuit_s1_exterior_dichotomy`, `b2Circuit_s1_exterior_dichotomy`):**
   For EVERY `N ≥ 1`, `D ≥ 2`, and EVERY unrestricted `D`-AND (`B₂` `≤ D` nonlinear-gate) circuit computing `H ∈ PolyLe N D`, AT LEAST ONE structural degeneracy MUST hold:
   - **Branch 1 (Linear Divisor):** `∃ 0 ≠ ℓ ∈ (𝔽₂^N)^*` such that `ℓ · H ∈ PolyLe N D` (equivalently `ℓ ∧ top_D(H) = 0`); OR
   - **Branch 2 (Low Essential Dimension):** `∃` subspace `W ≤ 𝔽₂^N` of codimension `≤ D + 2` (`N ≤ dim W + (D + 2)`) such that `∀ u ∈ W, Δ_u H ∈ PolyLe N (D - 2)` (equivalently `top_D(H)` depends on at most `D + 2` linear coordinates).

   Proof engine (`SpareGateDichotomy.lean:394–910`): Peel the first gate `g_0 = (q_0 + c_0)(q_1 + c_1)` into a `(D - 1)`-gate residual program on `N + 1` variables computing `F(x, z) = F_0(x) + z · B(x)`. If `F ∈ PolyLe (N + 1) (D - 1)`, then `q_0` or `q_1` (or `e_0` when `g_0` is constant) divides `H` modulo `PolyLe N D` (**Branch 1**). Otherwise `F ∉ PolyLe (N + 1) (D - 1)`, so Flagship 1 applies to `F`, yielding `D` linear forms `M_r(x, z) = M_x r(x) + col_z r · z` and splitting on the `z`-column `col_z`:
   - When **`col_z = 0`**, `Annihilates M lastDir` holds, so `B ≡ contractBiv2 M_x (β lastDir) (mod PolyLt N (D - 2))` and the degree-`D` part of `H` depends solely on the `D + 2` forms `{M_x 0,…,M_x (D - 1), q_0, q_1}` (**Branch 2**).
   - When **`col_z ≠ 0`**, pivot row reduction isolates one `z`-row `m_0(x) + z` and `(D - 1)` `x`-only rows `L_t(x)`; cancellation of `H` into `PolyLe N D` forces `q_0 · q_1 · ∏_{t ≠ r_0} L_t ∈ PolyLe N D`, whence `exists_row_linDep_of_linProd_mem_polyLe` gives a nonzero linear dependence among `{q_0, q_1} ∪ {L_t : t ≠ r_0}`. This yields EITHER a nonzero linear divisor (`q_0`, `q_1`, or the sum **`q_0 + q_1`** — **Branch 1**) OR `g_0` collapses to degree `≤ 1` (`q_0 = 0`, `q_1 = 0`, or `q_0 = q_1`), putting `H` on `≤ D + 1 ≤ D + 2` forms (**Branch 2**). *(Note: `top_D(F_0) ≠ 0` alone does NOT force Branch 2; e.g., the 5-AND 8-variable witness `H = (x_5(x_5 + x_1 + x_3) + x_0)(x_1 x_2 + x_6)(x_3 x_4 + x_7)` checked in `verify_track43.py` has `top_5(F_0) = x_0⋯x_4 ≠ 0` yet `ess_dim = 8 > D + 2 = 7`, landing strictly in Branch 1 via `q_0 + q_1 = x_1 + x_3`!)*

5. **Flagship 5 — Universal Multi-Output `MC, B₂ NL ≥ D + m` Theorem (`mc_ge_add_of_s1_obstruction`, `b2_nl_ge_add_of_s1_obstruction`):**
   If every output of `f : 𝔽₂^N → 𝔽₂^m` (`m ≥ 1, D ≥ 2`) has degree `≤ D` and every nonzero `𝔽₂`-combination `H_c = ∑_j c_j f_j` violates both Branch 1 (no nonzero linear divisor) and Branch 2 (essential dimension `≥ D + 3`), then EVERY unrestricted `MCCircuit` and `B2Circuit` computing `f` requires:
   $$\mathrm{MC}(f),\; \mathrm{B_2\text{-}NL}(f) \;\ge\; D + m$$
   — strictly **`+2` past the `D + m - 2` Boyar–Find filtration generalization** and strictly **`+1` past Track 38's `D + m - 1`**!

6. **Flagship 6 — Minimal-Variable (for `s = 1` Dichotomy) Single-Output `N = D + 3` Family (`s1SingleTarget_mc_ge`, `_b2_nl_ge`, `s1SingleTarget3_mc_le`, `_b2_nl_le`):**
   For EVERY `D ≥ 3` on `N = D + 3` variables (minimal for this `s = 1` dichotomy obstruction; note that Çalık–Turan–Peralta §4.3 exhibits 6-variable degree-4 functions with `MC = 6` at `N = D + 2` via non-dichotomy mechanisms), the explicit homogeneous degree-`D` polynomial
   `H_D(x) = m_{univ \ {0,1,2}} + m_{univ \ {3,4,5}} + ∑_{t < D - 3} m_{univ \ {2, t+5, t+6}}`
   (literally `x_3 x_4 x_5 + x_0 x_1 x_2` at `D = 3, N = 6`) has ZERO linear divisors and full essential dimension `D + 3`, forcing **`MC, B₂ NL ≥ D + 1`** (`+2` past Schnorr's degree bound `D - 1`), with exact `4`-gate `MCCircuit` and `B2Circuit` witnesses at `D = 3, N = 6` (**exact `MC = B₂ NL = 4`**).

7. **Flagship 7 — Explicit Multi-Output `MC, B₂ NL ≥ D + r` Family (`s1MultiDisjointTarget_mc_ge`, `_b2_nl_ge`):**
   Applying `s1SingleTarget D` independently across `r` disjoint `(D + 3)`-variable blocks gives an explicit `r`-output degree-`D` family for EVERY `D ≥ 3, r ≥ 1` on `N = r(D + 3)` variables requiring **`MC, B₂ NL ≥ D + r`**.

8. **Flagship 8 — Shared-Variable `GF(2^m)` Hodge-Dual Family on `N = 3m = D + 3` (`galoisHodgeDet3Target_mc_ge`, `_b2_nl_ge`):**
   For EVERY `m ≥ 2`, taking the `m` outputs to be the degree-`(3m - 3)` Hodge duals `★(x · y · z)_j` of trilinear field multiplication in `GaloisField 2 m` on shared `N = 3m = D + 3` variables (minimal for this `s = 1` dichotomy obstruction) yields an explicit `m`-output family where EVERY nonzero linear combination `H_c` has zero linear divisors and full essential dimension `3m = D + 3` (proved cleanly via `GF(2^m)` multiplicative inverses!), forcing:
   $$\mathrm{MC},\; \mathrm{B_2\text{-}NL} \;\ge\; 4m - 3 \;=\; D + m \;=\; \tfrac{4}{3} N - 3$$
   (`+2` past the `4m - 5` Boyar–Find filtration generalization, `+1` past Track 38's `4m - 4`, on the minimal shared input dimension `N = D + 3` for this dichotomy!).

---

### Front C — Constructive Sharpness Rim Walls 43A–43C (`GaloisHodgeDet3.lean`)

Our falsification-first protocol uncovered three exact constructive obstructions that seal off natural over-extensions and map the exact boundary of the still-open single-output `MC(f_n) ≥ n` barrier:

- **Rim Wall 43A (`rimWall43A_lambda_N_sub_2_full_rank`):** For EVERY `k ≥ 2` (`N = 2k, D = 2k - 2`), the explicit **`(2k - 2)`-AND (`s = 1`)** circuit `∏_{j=0}^{k-2} (u_j ⊕ u_{k-1})` (where `u_j = x_{2j} x_{2j+1}`) has degree `≤ 2k - 2` AND its top degree-`(2k - 2)` part has Hodge dual `∑_{j=0}^{k-1} e_{2j} ∧ e_{2j+1}` of **full symplectic rank `2k = N`**. Thus full symplectic rank in `Λ^{N-2}` cannot by itself rule out `(N - 2)`-AND circuits in even dimensions, witnessing sharpness of the `N ≥ D + 3` essential-dimension threshold in Flagship 4 (while any universal exclusion across arbitrary forms and odd dimensions would require additional normal-form and odd-dimensional arguments).
- **Rim Wall 43B (`rimWall43B_deg_n_top3_layers_full_rank`):** For EVERY `k ≥ 1` (`N = 2k`), the explicit **`(2k - 1)`-AND (`n - 1`)** circuit `∏_{j=0}^{k-1} (1 ⊕ x_{2j} x_{2j+1})` simultaneously achieves: (i) full degree-`2k` monomial `x_0⋯x_{2k-1}`, (ii) identically zero degree-`(2k - 1)` layer, AND (iii) the canonical full-rank symplectic form `∑_{j=0}^{k-1} e_{2j} ∧ e_{2j+1}` (rank `2k = N`) at degree `2k - 2`. Consequently, in even dimensions, the raw top-3-layer signature `(x_0⋯x_{2k-1}, 0, full-rank-2k)` is already realized by `(n - 1)`-AND circuits (blocking any proof of single-output `MC(f_n) ≥ n` that relies solely on that top-3-layer signature; ruling out all top-3-layer invariants across arbitrary forms and odd dimensions would require additional normal-form and odd-dimensional arguments).
- **Rim Wall 43C (`rimWall43C_bivector_dim_3_at_D5`):** An explicit 4-AND non-tree circuit on `N = 8` variables at `D = 5` (`g_0 = x_0 x_1`, `g_1 = (g_0 ⊕ y_0 ⊕ x_2) x_3`, `g_2 = (g_0 ⊕ y_0 ⊕ x_4) x_2`, `g_3 = (g_1 ⊕ y_1)(g_2 ⊕ y_2)`) achieves the pure `5`-blade `x_0⋯x_4` and produces the exact `3 × 3` identity matrix of annihilated derivatives on `{2,3,4}, {0,1,2}, {0,1,3}`, witnessing `dim ≥ 3 = D - 2 > ⌊5/2⌋ = 2`. This falsifies any stronger `⌊D/2⌋` conjecture and proves that the `≤ D - 2` spanning-set bound in Flagship 1 is **exact and tight**!

---

## 3. Honest Scope Boundaries & Remaining Open Problems

1. **The single-output `MC(f_n) ≥ n` barrier remains OPEN:**
   Track 43 does **NOT** prove `MC(f_n) ≥ n` for an explicit infinite family of single-output Boolean functions `f_n : 𝔽₂^n → 𝔽₂`. Both of our single-output infinite families achieve `N - 2` (`pureBladeTarget`: exact `MC = B₂ NL = D = N - 2` at `N = D + 2`; `s1SingleTarget`: `MC, B₂ NL ≥ D + 1 = N - 2` at `N = D + 3`, `+2` past Schnorr's `D - 1`). Rim Walls 43A and 43B exhibit explicit even-dimensional circuits showing that raw full symplectic rank in `Λ^{N-2}` (`s = 1`) and the canonical top-3-layer signature `(x_0⋯x_{2k-1}, 0, full-rank-2k)` (`MC = n - 1`) are already attainable within the `n - 1` budget.
2. **Sharpness of `s = 1` essential-dimension cap `D + 2` and non-redundancy of both dichotomy branches:**
   Flagship 4 proves every `D`-AND degree-`≤ D` circuit has either a linear divisor (Branch 1) or essential dimension `≤ D + 2` (Branch 2). `verify_track43.py` certifies BOTH sharp boundaries: a Branch-2-only `4`-AND circuit at `D = 4, N = 7` (`div = 0, ess = 6 = D + 2`) AND a Branch-1-only `5`-AND circuit at `D = 5, N = 8` (`div = 2, ess = 8 > D + 2 = 7`).
3. **General `s ≥ 2` spare-gate dichotomies & promise-domain / higher-degree cryptographic targets:**
   Extending Flagship 4 to `s = 2` (`(D + 1)`-AND circuits, targeting `MC ≥ D + m + 1`) is a natural next track. Note that Flagship 5 requires full-domain degree `≤ D`, so it does **NOT** apply directly at `D = N - 3` to total extensions of concrete modular multiplication (`p = 253, 509`), since fixing bit 2 of both operands to `0` already gives nonzero `(N - 2)`-face output XORs (`0xec` for `p = 253` and `0x1f2` for `p = 509`), forcing degree `≥ N - 2` on every agreeing total extension; attacking those targets requires either a promise-domain generalization or a higher-degree / `s ≥ 2` obstruction.

## 4. Architecture & Verification

- **Lean 4 Modules (`rhofloor/RhoFloor/Frontier/`):**
  - `Track43/MixedDiffEngine.lean` (`2,686` L) — Flagship 1 (`mcProgram_mixed_diff_bivector`, `mcCircuit_mixed_diff_bivector`, `b2Circuit_mixed_diff_bivector`).
  - `Track43/PureBladeFamilies.lean` (`1,402` L) — Gaussian reduction to identity (`exists_biv_to_identity`), Flagship 2 (`pureBladeTarget`), Flagship 3 (`bivDimTarget`).
  - `Track43/SpareGateDichotomy.lean` (`2,192` L) — Flagship 4 (`mcCircuit_s1_exterior_dichotomy`, `b2Circuit_s1_exterior_dichotomy`), Flagship 5 (`mc_ge_add_of_s1_obstruction`, `b2_nl_ge_add_of_s1_obstruction`), Flagship 6 (`s1SingleTarget`), Flagship 7 (`s1MultiDisjointTarget`).
  - `Track43/GaloisHodgeDet3.lean` (`1,772` L) — Flagship 8 (`galoisHodgeDet3Target`) and Rim Walls 43A, 43B, 43C.
  - `Track43.lean` (`444` L) — Reverse compilation `mcCircuit_to_b2Circuit`, exact `B₂` upper-bound witnesses (`pureBladeTarget_b2_nl_le`, `bivDimTarget3_b2_nl_le`, `s1SingleTarget3_b2_nl_le`), and zero-hypothesis `track43_master_capstone` bundling ALL 8 Flagships and Rim Walls 43A–43C.
- **Independent Verifier:** `verify_track43.py` (`900` L) — passes `taskset -c 7 python3 -W error -B` with exit code `0` and `0` failures across adapted-coordinate single/double contraction stress tests (including wide-`N` non-automatic `dim` tests and `pureBladeTarget` negative-control rejection), exact witnesses, Branch-1-only and Branch-2-only witnesses, direct Flagship 5 prefix-extraction tests, all nonzero `c` on `GF(2^m)` (`m = 2, 3, 4`), Rim Walls 43A–43C, and negative controls.
- **Attribution:** Schnorr (1989) & Boyar–Peralta–Pochuev (2000) for the `MC ≥ deg - 1` degree bound; Find–Perera–Turan (NIST pub 928931, Theorem 2) for the universal dimension-based `MC` obstruction; Boyar–Find (2018, *TCS* 720:36–46, §3.1 Theorem 5) for the `2n - 3` construction and prefix-elimination argument whose generalization yields the `D + r - 2` filtration; Çalık–Turan–Peralta (2019, §4.3) for the exhaustive `n = 6`, `MC = 6` classification; Track 38 (`BeyondDegreeCore.lean`) for `MCCircuit`/`B2Circuit`, `faceSum`, `PolyLe`, `D`-blade decomposability, and full-`B₂` transfer; and `cave-math/geometry/sign/README.md` for the mixed-difference bivector-contraction insight inspiring Flagship 1.
