# Track 7 Lean 4 Formalization Status (`RhoFloor/Frontier/Track7.lean`)

**File:** [Track7.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean) (`3,264` lines, `57` public theorems)  
**Toolchain:** Lean `v4.36.0` + Mathlib4 `v4.36.0` + `RhoFloor.Secp256k1`  
**Verification Command:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track7.lean
```
**Build & Audit Status:**
- Exit code `0`, **zero errors**, **zero warnings**
- **Zero `sorry`**, **zero `admit`**, **zero custom `axiom`**, **zero `native_decide`**
- Every theorem depends strictly on subsets of `[propext, Classical.choice, Quot.sound]`

---

## Theorem Index (`[ADVANCE]` vs. `[WALL]`)

### `[ADVANCE 1]` — Conditional `E_3(S) → M ≪ n^{1/(2+2ε)} → B ≫ n^{1-1/(2+2ε)}` Master Pipeline & Popular-Translate Anatomy

| Tag | Lean Theorem Name | Line | Mathematical Content |
|---|---|---:|---|
| `[ADVANCE]` | `nat_sq_sum_le_card_mul_sum_sq` | [L260](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L260) | Pure-integer finite Cauchy–Schwarz `(∑ f x)² ≤ |s| · ∑ (f x)²` over `ℕ`. |
| `[ADVANCE]` | `shift_add_cap_le_four` | [L404](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L404) | Self-contained Semaev `f_3` additive-shift fiber cap `≤ 4` for `x(P + sG) = x(P) + γ` on odd-order curves (`p ≥ 5`). |
| `[ADVANCE]` | `elliptic_almost_sidon_sum_rep_le_two` | [L576](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L576) | Self-contained pair-sum cap `r_{S+S}(s) ≤ 2` unordered distinct pairs on any lower-half line `x(kG) = c k + d` (`c ≠ 0`). |
| `[ADVANCE]` | `elliptic_almost_sidon_ordered_sum_rep_le_five` | [L730](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L730) | Ordered pair-sum cap `≤ 5` (including diagonal double `(k, k)`) directly from `elliptic_almost_sidon_sum_rep_le_two`. |
| `[ADVANCE]` | `e3_cauchy_lower_bound` | [L830](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L830) | Exact lower-half Cauchy lower bound `2 * M^6 ≤ 3 * n * E3 S` and `M^6 ≤ 3 * n * E3 S`. |
| `[ADVANCE]` | `e3_le_25_mul_E_ST` | [L872](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L872) | Exact pair-energy reduction `E3 S ≤ 25 * E(S, S + S)` from the ordered pair-sum cap `≤ 5`. |
| `[ADVANCE]` | `e3_le_25_mul_sum_J_a` | [L957](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L957) | Exact translate-incidence reduction `E3 S ≤ 25 * ∑_{a ∈ A} J_a` in `𝔽_p × E(𝔽_p)`. |
| `[ADVANCE]` | `curve_translate_inter_le_four` | [L1056](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1056) | **Unconditional `K_{2, 5}`-free cap:** `|(C + d₁) ∩ (C + d₂)| ≤ 4` for any distinct translates `d₁ ≠ d₂` in `𝔽_p × E(𝔽_p)`. |
| `[ADVANCE]` | `sum_J_inA_le_three_mul_cube` | [L1179](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1179) | **Unconditional in-`A` elimination:** `∑_{d ∈ A} M · |T ∩ (C + d)| ≤ 3 M³` whenever `|T| ≤ M²` (beating `M^4` by a full factor of `M`). |
| `[ADVANCE]` | `e3_le_25_mul_cube_plus_mu_out` | [L1276](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1276) | Exact non-`S` **integer** difference-multiplicity bound: assuming `μ_out` bounds `|(S + S) ∩ (S + d)|` for every integer `d ∉ S`, `E3 S ≤ 25 * (M³ + μ_out * M * |S + S|) ≤ 25 * (M³ + μ_out * M³)`. |
| `[ADVANCE]` | `conditional_e3_saving_line_cap` | [L1412](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1412) | Integer-cleared line cap: `E3(S)^q ≤ C · M^{4q - r} ⇒ M^{2q + r} ≤ (3 n)^q C` (strictly sub-`√n` for fixed `r > 0` and uniform `C`; `r = 0` recovers the `√n` ceiling). |
| `[ADVANCE]` | `conditional_e3_saving_affine_bank_floor` | [L1430](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1430) | Affine-bank branch floor: `((n - 1)/2)^{2q + r} ≤ (3 n)^q C · B^{2q + r}` (strictly super-`√n` for fixed `r > 0` and uniform `C`; handles constant branches `c = 0` unconditionally). |
| `[ADVANCE]` | `conditional_e3_eps_one_sixth_showcase` | [L1503](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1503) | Concrete `ε = 1/6` (`q = 3, r = 1`) showcase: `E3(S)^3 ≤ C · M^{11} ⇒ M^7 ≤ 27 C n^3` (`M ≪ n^{3/7}`) and `((n - 1)/2)^7 ≤ 27 C n^3 B^7` (`B ≫ n^{4/7}`). |

### `[ADVANCE 2]` — Paul's Triangle-Flip, Collinearity, Oriented Parabola Determinant, & Universal Curvature-Slope Theorems (Any Field `K`)

| Tag | Lean Theorem Name | Line | Mathematical Content |
|---|---|---:|---|
| `[ADVANCE]` | `triDet_eq_det3` | [L1550](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1550) | `triDet x₁ y₁ x₂ y₂ x₃ y₃ = det [[1, x₁, y₁], [1, x₂, y₂], [1, x₃, y₃]]` over any commutative ring `K`. |
| `[ADVANCE]` | `triDet_neg_all` / `triDet_flip_one` / `triDet_flip_one_ne` | [L1559](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1559)–[L1569](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1569) | Full reflection negates `triDet`; single-vertex flip `y₁ ↦ -y₁` shifts `triDet` by `+2(x₂ - x₃) y₁` (strictly nonzero when `char K ≠ 2`, `x₂ ≠ x₃`, and `y₁ ≠ 0`). |
| `[ADVANCE]` | `triDet_eq_zero_iff_add_eq_zero` | [L1584](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1584) | **Paul's 3-Point Collinearity / Flip Theorem:** over ANY field `K`, for nonsingular affine points with distinct `x`-coordinates on `y² = x³ + a x + b`, `triDet(P₁, P₂, P₃) = 0 ↔ P₁ + P₂ + P₃ = 0`. |
| `[ADVANCE]` | `parabolaDet4_eq_vand3_mul_sub` | [L1656](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1656) | Exact Lagrange factorization `parabolaDet4(P₁, P₂, P₃, P₄) = V(x₁, x₂, x₃) · (y₄ - (α x₄² + β x₄ + γ))`. |
| `[ADVANCE]` | `parabolaDet4_eq_zero_iff_sum_eq` | [L1936](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L1936) | **4-Point Oriented Parabola Characterization:** over ANY field `K`, for nonsingular affine points with all four `x`-coordinates pairwise distinct, `parabolaDet4(P₁, P₂, P₃, -P_H) = 0 ↔ P₁ + P₂ + P₃ = P_H`. |
| `[ADVANCE]` | `paul_triangle_curvature_slope_identity` | [L2043](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2043) | **Universal Curvature-Slope Law:** for nonsingular affine points with distinct vertex `x`-coordinates and `x₁ ≠ x_H`, `triDet(P₁, P₂, P₃) · (slope(P₁, -P_H) + slope(P₂, P₃)) = vand3(x₁, x₂, x₃)` whenever `P₁ + P₂ + P₃ = P_H`. |
| `[ADVANCE]` | `paul_parabola_curvature_quadratic` | [L2076](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2076) | Exact line curvature quadratic `(2 x₁ + x_H - X_H) α² - 2 slope(P₁, -P_H) α + 1 = 0` (under distinct vertex `x`-coordinates and `x₁ ≠ x_H`). |
| `[ADVANCE]` | `paul_curvature_injective_on_hook` | [L2110](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2110) | Membership rigidity (`char K ≠ 2`, distinct `x`-coordinates, `x_i ≠ x_H`, `u₁ ≠ x_H`, shared curvature `α`): proves `u₁ ∈ {x₁, x₂, x₃}` (giving unordered-set injectivity on balancing triples at `(P_H, X_H)` by permuting `u₁, u₂, u₃`). |
| `[ADVANCE]` | `real_secp_inflection_sign` | [L2238](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2238) | Exact algebraic sign law for the numerator `3 x (x³ + 4 b)` of `y''` on `y² = x³ + b` assuming `b > 0` and `x³ + b > 0` (analytic differentiation, concavity, and chord inequalities are prose context). |

### `[WALL 1]`, `[WALL 2]`, & `[WALL 3]` — Three Kernel-Verified Rim Walls

| Tag | Lean Theorem Name | Line | Mathematical Content |
|---|---|---:|---|
| `[WALL]` | `order_G433` / `curve433_swPt_eq_ec` | [L2565](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2565)–[L2599](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2599) | Kernel-verified `E₄₃₃ : y² = x³ + 7` over `𝔽_433`, `G₄₃₃ = (1, 21)`, `addOrderOf G₄₃₃ = 397`, and universal computable coordinate bridge. |
| `[WALL]` | `wall1_disjoint_triple_echo_433` | [L2688](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2688) | **Wall 1 (Astra Test 7 Witness):** On `x = 331 k + 427`, `S₄₃₃ = {15, 26, 119, 129, 139, 140}` contains disjoint triples `(15, 129, 140)` and `(26, 119, 139)` both summing to `284`, with `E3 = 1512`, `E(S, S+S) = 350`, `triDet = 403, 389`, `parabolaDet4 = 0`, and curvatures `303 ≠ 314`. |
| `[WALL]` | `sidon_dense_e3_wall` | [L2782](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2782) | **Wall 2A (Dense Sidon Floor):** Any `S ⊆ {1, ..., L}` obeys `|S|^6 ≤ 3 L · E3(S)`. |
| `[WALL]` | `wall2_singer_q7_sidon_witness` | [L2823](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2823) | **Wall 2B (Singer Sidon Witness):** `singerQ7 = {1, 2, 4, 14, 33, 37, 44, 53}` (`M = 8, L = 57`) satisfies strict Sidon `r_{S+S} ≤ 1` and `r_{S-S} ≤ 1`, yet `E3 = 3326 > (4/5) * 8^4`. |
| `[WALL]` | `wall3_full_curve_e3_wall` | [L2850](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L2850) | **Wall 3 (Cyclic-Subgroup / Full-Curve Wall):** For any prime `p ≥ 5` and odd-order point `G` of order `n ≥ 3`, the cyclic-subgroup graph `C = {(x(kG), kG) : 1 ≤ k < n} ⊆ 𝔽_p × E(𝔽_p)` (`|C| = n - 1`; the full curve graph when `G` generates `E(𝔽_p)`) obeys BOTH `r_{C+C}(u, Q) ≤ 5` ordered AND `|(C + d₁) ∩ (C + d₂)| ≤ 4`, yet `(n - 1)^6 ≤ p * n * E3_grp C` (hence `E3_grp C ≳ |C|^4` whenever `n ≍ p`). |
| `[MASTER]` | `track7_frontier_master_summary` | [L3244](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean#L3244) | Unified capstone bundling Wall 1, Wall 2, and the `y² = x³ + 7` flex sign law. |

---

## Verbatim `#print axioms` Output

Checked via `lake env lean --stdin` against the finalized `RhoFloor/Frontier/Track7.lean`:

```text
'RhoFloor.Frontier.Track7.e3_cauchy_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.elliptic_almost_sidon_sum_rep_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.elliptic_almost_sidon_ordered_sum_rep_le_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.e3_le_25_mul_E_ST' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.e3_le_25_mul_sum_J_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.curve_translate_inter_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.sum_J_inA_le_three_mul_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.e3_le_25_mul_cube_plus_mu_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.conditional_e3_saving_line_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.conditional_e3_saving_affine_bank_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.conditional_e3_eps_one_sixth_showcase' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.triDet_eq_det3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.triDet_neg_all' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track7.triDet_flip_one' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track7.triDet_flip_one_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.triDet_eq_zero_iff_add_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.parabolaDet4_eq_vand3_mul_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.parabolaDet4_eq_zero_iff_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.paul_triangle_curvature_slope_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.paul_parabola_curvature_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.paul_curvature_injective_on_hook' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.real_secp_inflection_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.order_G433' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.curve433_swPt_eq_ec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.wall1_disjoint_triple_echo_433' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.sidon_dense_e3_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.wall2_singer_q7_sidon_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.wall3_full_curve_e3_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track7.track7_frontier_master_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Sharpest Remaining Frontier Fence

Nothing in `Track7.lean` claims an unconditional sub-$\sqrt{n}$ single-line bound or an unconditional $B \gg n^{1/2 + \delta}$ unrestricted affine-bank lower bound. Together, the two Advances and three Walls isolate the exact remaining Fence:

- **The Oriented Curve-Translate / Non-`A` Popular-Translate Fence:**  
  All in-`A` translates `t - a ∈ A` are unconditionally eliminated (`≤ 3 M³`, `sum_J_inA_le_three_mul_cube`). Pure pair/difference bounds cannot beat `M^4` (`wall2_singer_q7_sidon_witness`), and full-curve `𝔽_p × E(𝔽_p)` incidence arguments that ignore `M ≪ p^{1 - δ}` cannot beat `M^4` (`wall3_full_curve_e3_wall`). Replacing `x`-only Semaev by Paul's `(x, y)`-orientation improves the balanced `M² × M² → M³` translate incidence problem from `d_lin = 9` (`K_{2, 17}`-free) down to **`d_lin = 7` (`K_{2, 5}`-free)** — still strictly above Rudnev's `ℙ³` ceiling (`d_lin ≤ 4`). Crossing `√n` reduces cleanly to beating `O(N^{3/2})` to `O(N^{3/2 - δ})` for the `d_lin = 7`, `K_{2, 5}`-free oriented translate family `C + d` in the small-set regime `N ≈ p` (ambient size `p²`), OR directly bounding non-`A` translate multiplicities `μ_out = max_{d ∉ A} |(A + A) ∩ (A + d)| ≪ M^{1 - 2ε}` via `e3_le_25_mul_cube_plus_mu_out`.
