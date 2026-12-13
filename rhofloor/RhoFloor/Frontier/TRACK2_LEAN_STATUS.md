# Track 2 Lean 4 Formalization Status (`RhoFloor/Frontier/Track2.lean`)

**File:** [Track2.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean) (`3,723` lines, `91` public theorems)  
**Toolchain:** Lean `v4.36.0` + Mathlib4 `v4.36.0` + `RhoFloor.Secp256k1` (kernel-verified Bitcoin `secp256k1`)  
**Verification Command:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track2.lean
```
**Build & Audit Status:**
- Exit code `0`, **zero errors**, **zero warnings**
- **Zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`**
- Every theorem depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`

---

## Theorem Index (`[ADVANCE]` vs. `[WALL]`)

### `[ADVANCE 1]` — Unconditional `x`-Only `6BD` / `3BD` Router Floors, Automatic Polynomial-Wire Non-Antisymmetry, `[m]`-Degree-Gap Repair, & Concrete `secp256k1` Floors (Theorems 3A, 3B, 1B)

| Tag | Lean Theorem Name | Line | Mathematical Content |
|---|---|---:|---|
| `[ADVANCE]` | `sw_eval_reduce_eq` | [L362](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L362) | Canonical short-Weierstrass reduction `P(x, y) = A(x) + y·B(x)` on `y² = x³ + a·x + b`. |
| `[ADVANCE]` | `sw_two_mul_natDegree_reduceA_le` | [L401](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L401) | Degree bound `2 * deg(A) ≤ 3 * totalDegree(P)`. |
| `[ADVANCE]` | `sw_two_mul_natDegree_reduceB_add_three_le` | [L433](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L433) | Degree bound `2 * deg(B) + 3 ≤ 3 * totalDegree(P)` when `B ≠ 0`. |
| `[ADVANCE]` | `tracePoly_eval_eq` | [L627](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L627) | Exact univariate negation-trace identity `H(x) = P(x,y)Q(x,-y) + P(x,-y)Q(x,y) - n·Q(x,y)Q(x,-y)`. |
| `[ADVANCE]` | `tracePoly_natDegree_le` | [L644](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L644) | `deg(tracePoly a b n P Q) ≤ 3 * D` for `totalDegree P, Q ≤ D`. |
| `[ADVANCE]` | `xonly_non_antisym_bucket_card_le` | [L726](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L726) | **Theorem 3A (per-bucket):** Every non-`n`-antisymmetric rational branch holds `≤ 6 * D` points. |
| `[ADVANCE]` | `xonly_non_antisym_poly_bucket_card_le` | [L752](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L752) | **Theorem 3A (per-bucket polynomial):** Every non-`n`-antisymmetric polynomial branch holds `≤ 3 * D` points. |
| `[ADVANCE]` | `xonly_non_antisym_rat_bank_floor` | [L793](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L793) | **Theorem 3A (global `6BD`):** Exact `x`-only `RoutedRatBank(p, B)` with trace exclusion forces `n - 1 ≤ 6 * B * D`. |
| `[ADVANCE]` | `xonly_non_antisym_poly_bank_floor` | [L831](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L831) | **Theorem 3A (global `3BD`):** Exact `x`-only polynomial `RoutedRatBank(p, B)` forces `n - 1 ≤ 3 * B * D`. |
| `[ADVANCE]` | `norm_poly_natDegree_gt` | [L908](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L908) | Degree-parity non-cancellation: `deg(A) ≥ 1 ⇒ A² - g·C² ≠ 0 ∧ deg(A) < deg(A² - g·C²)`. |
| `[ADVANCE]` | `poly_one_A_norm_linear_indep` | [L942](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L942) | Linear independence of `{1, A, A² - g·C²}` in `𝔽_p[X]` whenever `deg(A) ≥ 1`. |
| `[ADVANCE]` | `shared_poly_wire_trace_ne_zero_auto` | [L985](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L985) | **Corollary 3B:** For a single shared polynomial wire with `deg(A) ≥ 1`, every used Möbius branch is automatically non-`n`-antisymmetric (`tracePoly ≠ 0`). |
| `[ADVANCE]` | `xonly_shared_poly_wire_mobius_floor` | [L1092](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1092) | **Corollary 3B (`6 B D_w`):** Unconditional `n - 1 ≤ 6 * B * D_w` for Möbius combiners (zero trace-exclusion assumption). |
| `[ADVANCE]` | `xonly_shared_poly_wire_affine_degA_floor` | [L1108](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1108) | **Corollary 3B (`2 B deg A`):** Sharper `n - 1 ≤ 2 * B * deg(A)` for affine combiners. |
| `[ADVANCE]` | `xonly_shared_poly_wire_affine_floor` | [L1183](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1183) | **Corollary 3B (`3 B D_w`):** Unconditional `n - 1 ≤ 3 * B * D_w` for affine combiners. |
| `[ADVANCE]` | `degree_gap_mul_choice` | [L1205](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1205) | **Theorem 1B:** `m = Nat.sqrt (H / 2) + 1` satisfies `1 ≤ m < p` and strict degree gap `H < 2 * m²`. |
| `[ADVANCE]` | `degree_gap_mul_edge_lower_bound` | [L1227](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1227) | **Theorem 1B:** Positive-multiplicity `[m]`-transition edge cover bound `N ≤ μ_m · B² + 2 B`. |
| `[ADVANCE]` | `secp256k1_n_sub_one_gt_6_mul_2pow253` | [L1264](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1264) | Exact integer arithmetic: `6 * 2^160 * 2^93 < Secp256k1.n - 1` and `3 * 2^160 * 2^94 < Secp256k1.n - 1`. |
| `[ADVANCE]` | `secp256k1_xonly_mobius_floor_2pow160` | [L1273](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1273) | Concrete `secp256k1` `RoutedRatBank` at `B = 2^160`: `2^93 < D` and `D ≤ 2^depth → 94 ≤ depth`. |
| `[ADVANCE]` | `secp256k1_xonly_poly_floor_2pow160` | [L1306](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1306) | Concrete `secp256k1` polynomial `RoutedRatBank` at `B = 2^160`: `2^94 < D` and `D ≤ 2^depth → 95 ≤ depth`. |
| `[ADVANCE]` | `secp256k1_shared_poly_wire_floors_2pow160` | [L1338](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1338) | Concrete `secp256k1` shared-polynomial-wire circuit at `B = 2^160`: `2^93 < D_w` (`depth ≥ 94`) Möbius and `2^94 < D_w` (`depth ≥ 95`) affine, with zero trace-exclusion assumption. |

### `[ADVANCE 2]` — 5-Line Diagonal Cross-Ratio Quadric Rank `C(M - 2, 2)` (Theorem 2A)

| Tag | Lean Theorem Name | Line | Mathematical Content |
|---|---|---:|---|
| `[ADVANCE]` | `card_rowIdx` / `card_symIdx` / `choose_two_sub_choose_sub_two` | [L1430](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1430)–[L1470](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1470) | Exact cardinalities `|RowIdx M| = C(M - 2, 2)`, `|SymIdx M| = C(M, 2)`, and `C(M, 2) - C(M - 2, 2) = 2M - 3` for all `M ≥ 3`. |
| `[ADVANCE]` | `crossRatioMatrix_mulVec_sq` | [L1506](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1506) | **Theorem 2A (Part 1):** Exact 5-line bilinear identity linking `crossRatioMatrix hM k` on `u_r u_s` (`u_t = w_t - w_0`) to the 2-anchor cross-ratio quadric over any commutative ring `K`. |
| `[ADVANCE]` | `crossRatioMatrix_mobius_mem_ker` | [L1574](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1574) | Cross-ratio invariance: any invertible Möbius relation `k t = (a w_t + b)/(c w_t + d)` places `u_r u_s` in `ker(ℛ_S)`. |
| `[ADVANCE]` | `crossRatioMatrix_pivot_diag` | [L1597](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1597) | **Theorem 2A (Part 2):** Submatrix on `C(M - 2, 2)` pivot columns `pivotCol row` is strictly diagonal with entries `(k 0 - k 1)(k j - k i)`. |
| `[ADVANCE]` | `crossRatioMatrix_mul_rightInv` | [L1624](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1624) | Explicit right inverse `crossRatioMatrix hM k * crossRatioRightInv hM k = 1` over any field `K`. |
| `[ADVANCE]` | `crossRatioMatrix_rows_linearIndependent` | [L1652](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1652) | Linear independence of all `C(M - 2, 2)` rows over any field `K` and any `M ≥ 3` with injective `k`. |
| `[ADVANCE]` | `crossRatioMatrix_rank_and_nullity` | [L1681](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1681) | **Theorem 2A (Rank & Nullity):** Unconditionally `rank(ℛ_S) = Nat.choose (M - 2) 2` and `finrank(ker ℛ_S) = 2 * M - 3` over any field `K` and any `M ≥ 3`. |

### `[ADVANCE 3]` — KST Bipartite Forcing, Concrete `secp256k1` Cutoffs, Phase 2 Abel–Jacobi Shift Fiber Bounds, & 6-Line Elliptic Almost-Sidon Lemma

| Tag | Lean Theorem Name | Line | Mathematical Content |
|---|---|---:|---|
| `[ADVANCE]` | `kst_double_counting` | [L1725](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1725) | Exact combinatorial KST double-counting inequality `∑_v C(deg_R(v), r) ≤ (t - 1) * C(|α|, r)` for `K_{r,t}`-free graphs. |
| `[ADVANCE]` | `nat_pow_sum_le_card_mul_sum_pow` | [L1792](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1792) | Elementary tangent-line proof of `(∑ f v)^r ≤ |s|^{r-1} ∑ (f v)^r` over `ℕ` (zero real-analysis imports). |
| `[ADVANCE]` | `kst_biclique_forcing` | [L1863](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1863) | **Lemma 1.2:** Pure-integer KST biclique forcing `(t - 1) B^{2r-1} ≤ (e - (r - 1)B)^r ⇒ HasBiclique adj r t`. |
| `[ADVANCE]` | `kst_multiplicity_forcing` | [L1935](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1935) | **Theorem 1:** Multiplicity-capped transition KST forcing under `KSTSufficient N r t μ dropConst B`. |
| `[ADVANCE]` | `theorem_1B_mul_m_kst_biclique_forcing` | [L1965](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1965) | **Theorem 1B:** Connects `m = ⌊√(H/2)⌋ + 1` degree gap directly to `[m]`-linked KST `K_{r, t}` forcing. |
| `[ADVANCE]` | `secp256k1_kst_cutoffs_exact` | [L1999](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L1999) | All 8 exact `secp256k1` integer-power KST cutoffs: `150.68` (`2^3767 < B^25`), `151.28` (`2^3782 < B^25`), `151.88` (`2^3797 < B^25`), `143.30` (`2^1433 < B^10`), `143.875` (`2^1151 < B^8`), `144.63` (`2^14463 < B^100`), `167.275` (`2^6691 < B^40`), `167.06` (`2^8353 < B^50`). |
| `[ADVANCE]` | `shiftSemaevPoly_natDegree_le_four` / `shiftSemaevPoly_ne_zero` | [L2075](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L2075)–[L2107](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L2107) | Semaev `f_3` elimination polynomial for `x(P + R) = M(x(P))` has degree `≤ 4` and is unconditionally nonzero by even-vs-odd degree parity (`deg g = 3`). |
| `[ADVANCE]` | `abel_jacobi_shift_x_mobius_cap_le_four` | [L2170](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L2170) | **Phase 2 Abel–Jacobi Shift Lemma (`w = x`):** Unconditional pure-polynomial proof that `x(P + sG) = M(x(P))` has `≤ 4` solutions for every invertible Möbius/affine `M` and every `1 ≤ s < n` (odd order, `p ≥ 5`). |
| `[ADVANCE]` | `abel_jacobi_shift_pole_noncancellation` | [L2374](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L2374) | **Phase 2 Abel–Jacobi Non-Cancellation:** `d • (-(s • G)) ≠ 0` for `n` prime, `1 ≤ d < n`, `1 ≤ s < n`. |
| `[ADVANCE]` | `abel_jacobi_shift_general_fiber_bound` | [L2394](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L2394) | **Phase 2 General Shift Fiber Bound:** `≤ 2 * d` fiber cap under the explicit rational-map pole-degree hypothesis. |
| `[ADVANCE]` | `elliptic_almost_sidon_sum_rep_le_two` | [L2429](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L2429) | **Phase 2 6-Line Elliptic Almost-Sidon Lemma:** Any lower-half set `S` on `x(kG) = c·k + d` (`c ≠ 0`) satisfies `r_{S+S}(s) ≤ 2` unordered pairs for every sum `s`. |
| `[ADVANCE]` | `elliptic_almost_sidon_card_le` | [L2603](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L2603) | Immediate cardinality floor `S.card * (S.card - 1) ≤ 4 * (n - 2)` and `S.card ≤ Nat.sqrt (4 * n) + 1` (zero division polynomials). |
| `[ADVANCE]` | `elliptic_almost_sidon_diff_rep_le_four` | [L2712](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L2712) | Full-curve difference multiplicity bound `r_{S-S}(s) ≤ 4` for every shift `1 ≤ s < n`. |

### `[WALL 1]` — Size-8 Möbius Counterexample Wall (Proposition 2B over `𝔽_211`, `n = 199`)

| Tag | Lean Theorem Name | Line | Mathematical Content |
|---|---|---:|---|
| `[WALL]` | `order_G211` / `curve211_swPt_eq_ec` | [L3069](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3069)–[L3105](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3105) | Kernel-verified `E₂₁₁ : y² = x³ + 7` over `𝔽_211`, `G₂₁₁ = (3, 33)`, `addOrderOf G₂₁₁ = 199`, and universal computable coordinate bridge. |
| `[WALL]` | `wall1_eight_point_mobius_witness` | [L3206](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3206) | **Proposition 2B:** Invertible `M(t) = (t + 190)/(7t + 147)` (`det = 83 ≠ 0`) matches `M(x(k·G₂₁₁)) = k` with nonzero denominators on all **8 distinct points** `k ∈ {21, 55, 108, 127, 136, 147, 154, 158}`. |
| `[WALL]` | `wall1_rank_drop_and_control_contrast` | [L3234](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3234) | Ambient cross-ratio rank is `15/15`, yet evaluated `D = 1` rank drops to **exact `2/3`** (annihilating `x ⊙ x = ![1, 0, 0]`), vs. **full `3/3`** on control `[1..8]`. |
| `[WALL]` | `wall1_refutes_solo_bucket_bound_gt_one_eighth` | [L3302](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3302) | Refutes any universal single-bucket lower bound `M ≤ 7 * D` (or `c * M ≤ D` with `c > 1/8`). |

### `[WALL 2]` — Curve-Only `K_{3, 7}` Witness Wall (Proposition 1C & Phase 2 Wall A2 over `𝔽_211`, `n = 199`)

| Tag | Lean Theorem Name | Line | Mathematical Content |
|---|---|---:|---|
| `[WALL]` | `wall2_curve_only_K37_witness` | [L3433](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3433) | **Proposition 1C:** 10 pairwise distinct non-constant lines, 21 lower-half starts, **42 strictly pairwise distinct curve endpoints**, all **21 affine doubling equations** satisfied, all **42 assigned outputs** pairwise distinct in `[1, 198]` (left outputs in `[1, 99]`), first output `94 ≠ 71` (non-ECDLP). |
| `[WALL]` | `wall2_homogeneous_matrix_rank_18` | [L3504](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3504) | The `21 × 20` homogeneous affine doubling matrix has **exact rank `18 / 20`** (2D kernel: witness + `(+1, +2)` shift). |
| `[WALL]` | `wall2_coupled_red_blue_fake_edges` | [L3559](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3559) | **Phase 2 Wall A2:** Disjoint forward blue edge `(L₀ → R₁, k = 56)` and disjoint reverse blue edge `(R₄ → L₀, k = 100)` hold on the **exact same 10 fake lines** with `{56G, 57G, 100G, 101G}` disjoint from all 42 red endpoints. |
| `[WALL]` | `wall2_coupled_red_blue_full_rank_20` | [L3658](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3658) | **Phase 2 Wall A2 (Full-Rank Uniqueness):** Coupled `20 × 20` red+blue matrix has **full rank `20 / 20`** — zero remaining symmetries, unique solution in `𝔽_211^{20}`, and it STILL certifies the 10 fake non-ECDLP lines! |
| `[MASTER]` | `track2_frontier_master_summary` | [L3698](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track2.lean#L3698) | Unified capstone bundling concrete `secp256k1` floors, KST cutoffs, Wall 1, and Wall 2. |

---

## Verbatim `#print axioms` Output

Checked via `lake env lean --stdin` against the finalized `RhoFloor/Frontier/Track2.lean`:

```text
'RhoFloor.Frontier.Track2.xonly_non_antisym_bucket_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.xonly_non_antisym_poly_bucket_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.xonly_non_antisym_rat_bank_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.xonly_non_antisym_poly_bank_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.shared_poly_wire_trace_ne_zero_auto' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.xonly_shared_poly_wire_mobius_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.xonly_shared_poly_wire_affine_degA_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.xonly_shared_poly_wire_affine_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.degree_gap_mul_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.secp256k1_n_sub_one_gt_6_mul_2pow253' depends on axioms: [propext]
'RhoFloor.Frontier.Track2.secp256k1_xonly_mobius_floor_2pow160' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.secp256k1_xonly_poly_floor_2pow160' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.secp256k1_shared_poly_wire_floors_2pow160' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.crossRatioMatrix_mulVec_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.crossRatioMatrix_mobius_mem_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.crossRatioMatrix_pivot_diag' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track2.crossRatioMatrix_rows_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.crossRatioMatrix_rank_and_nullity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.kst_double_counting' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.kst_biclique_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.kst_multiplicity_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.theorem_1B_mul_m_kst_biclique_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.secp256k1_kst_cutoffs_exact' depends on axioms: [propext]
'RhoFloor.Frontier.Track2.abel_jacobi_shift_x_mobius_cap_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.abel_jacobi_shift_pole_noncancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.abel_jacobi_shift_general_fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.elliptic_almost_sidon_sum_rep_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.elliptic_almost_sidon_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.elliptic_almost_sidon_diff_rep_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.order_G211' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.wall1_eight_point_mobius_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.wall1_rank_drop_and_control_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.wall1_refutes_solo_bucket_bound_gt_one_eighth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.wall2_curve_only_K37_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.wall2_homogeneous_matrix_rank_18' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.wall2_coupled_red_blue_fake_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.wall2_coupled_red_blue_full_rank_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track2.track2_frontier_master_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## What Remains Open (The True-ECDLP Frontier Fences)

Nothing in `Track2.lean` claims an unconditional unrestricted-router impossibility beyond the birthday threshold `B = Θ(√n)`. The two sharp open Fences explicitly isolated by the Advances and Walls above are:

1. **The True-ECDLP `K_{3, 7}` / `K_{4, 13}` / `K_{2, 3}` Fence:**  
   Advance 3 forces a partition-valid doubling-linked (or `+G`-shift-linked) `K_{3, 7}` (affine `w = x` up to `B ≈ 2^151.88`), `K_{4, 13}` (Möbius `w = x` up to `B ≈ 2^144.63`), or `K_{2, 3}` (`x`-only odd `w = y` up to `B ≈ 2^167.27`) on `secp256k1`. Wall 2 (`wall2_curve_only_K37_witness`, `wall2_coupled_red_blue_full_rank_20`) proves unconditionally that **bare curve-only doubling and `+G`-shift equations** — even with 42 distinct endpoints and full `20/20` coupled matrix rank — cannot exclude `K_{3, 7}`. Ruling out a *true-ECDLP* `K_{3, 7}` (using the global discrete-log ordering `k ↦ k·G` or `n ≠ p` arithmetic) remains open for cryptographic curves such as `secp256k1`.
2. **The Phase 2 Finite-Field Semaev Incidence Fence (Sub-`√n` Single-Line Bound):**  
   The 6-Line Elliptic Almost-Sidon Lemma (`elliptic_almost_sidon_card_le`) proves `|S| ≤ ⌊2√n⌋ + 1` on any single line `x(k·G) = c·k + d`, hitting the square-root barrier. Beating `O(N^{3/2})` to `O(N^{3/2 - ε})` over `𝔽_p` for the 2-parameter bi-degree `(2, 2)` Semaev curve family `f_3(u - γ, x_R, v) = 0` (whose linearization dimension `d_lin = 9`, or `7` in `(x, y)` chord coordinates, sits above Rudnev's `d_lin ≤ 4` `ℙ³` point-plane ceiling) would yield `|S| = O(n^{1/2 - δ})` and an unconditional unrestricted-router bound `B = Ω(n^{1/2 + δ})`, bypassing KST and `K_{3, 7}` altogether.
