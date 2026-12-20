# Round 67L-N · Lean 4.36.0 formalization of Seam 66N

**Scope.** This round formalizes Seam 66N. It covers the fractional row-order cover of stored Stabbing Planes, the exact debt rule, and a theorem showing that the threshold must be `≥ 1`. It shows that the unchanged 65N family compiles in polynomial size. It proves the conditional lower bound (9) and the width-two `R(CP)` cut-law ledger (2).
**Base.** `bbf4f5d`. The work ran on CPU Core 7.
**Files written.** There are exactly two:

* `rhofloor/RhoFloor/Frontier/Round67L/Lane66NFracRowOrderSP.lean`
* `rhofloor/sketches/lean_round67l/REPORT_67L_N_FRAC_ROW_SP.md` (this file)

No other file was touched. I ran no `lake build` and no mutating `git` command.

## 1. Build and audit

| Item | Result |
|---|---|
| Command | `cd rhofloor && taskset -c 7 lake env lean RhoFloor/Frontier/Round67L/Lane66NFracRowOrderSP.lean` |
| Output | **empty**: 0 errors, 0 warnings, 0 linter messages |
| Compile time, Core 7 | **≈ 15.0 s wall** (12.5 s user) on two consecutive runs. Earlier runs on a less loaded machine took 13.8 s. |
| Imports | `Mathlib` only. Nothing from `Round62L` was needed. |
| Size | **2,375 lines**. Of these, 2,095 are neither blank nor `--` comment lines. |
| Theorems | **120** source-level `theorem` declarations, plus 81 `def`/`structure`/`inductive`/`instance`/`abbrev`. |
| Banned-token scan | A plain substring `grep` over the whole Lean file, comments included, finds **0 hits** for each of the ten tokens on the lane's banned list. It also finds 0 hits for the two path patterns. This is stricter than the comment-aware scanner in `scripts/Axioms.lean`. This report also contains no personal paths. |
| Kernel-only computation | 8 uses of `decide +kernel`, which is ordinary kernel reduction with no compiled code. They cover the triangle cover, the F1 instance, the 512-mask census and the zero-gap instance. |

### 1.1 Axiom audit

I appended a metaprogram to a scratch copy of the file. It walks **every** constant under `RhoFloor.Round67L.Lane66N`: 572 declarations, 279 of them theorem-kind constants, auxiliary ones included. On each it calls `Lean.collectAxioms`.

* **Union of all axioms used:** `[Quot.sound, Classical.choice, propext]`.
* **Declarations using anything else:** **none**.

`#print axioms` on the 43 headline theorems:

| Theorem | `#print axioms` |
|---|---|
| `demand_lemma`, `omitted_le_debt`, `exact_debt_rule_iff`, `strict_rule_breaks_coverage`, `triangle_mask_census`, `triangle_zero_gap` | `[propext, Classical.choice, Quot.sound]` |
| `tri_fractional_price`, `tri_integral_price`, `Feasible.matching_le`, `rectCover_feasible`, `equality_price` | `[propext, Classical.choice, Quot.sound]` |
| `adaptive_collapse` | `[propext, Quot.sound]` |
| `functional9_eq`, `storeTrue_iff_promise`, `split_transfer`, `StoredSP.compile_fail_sound`, `store_census` | `[propext, Classical.choice, Quot.sound]` |
| `Shape.truth_iff_rect` | `[propext, Quot.sound]` |
| `Shape.two_orders`, `Shape.split_diagonal_two`, `Family65N.compile_bound` | `[propext, Classical.choice, Quot.sound]` |
| `leaf_step`, `functional9_lower_bound`, `functional9_lower_bound_sum` | `[propext, Classical.choice, Quot.sound]` |
| `price_ledger`, `ledger_a16_max`, `T3_integral_iff`, `level_tail_bound`, `strip_seven` | `[propext, Classical.choice, Quot.sound]` |
| `volume_bound`, `volume_probability`, `collinear_breaks_product`, `exact_agreement`, `tube_mass` | `[propext, Classical.choice, Quot.sound]` |
| `rounding_doubles`, `oneHot_distance`, `face_count` | `[propext, Classical.choice, Quot.sound]` |
| `size_from_theta`, `theta_sandwich`, `no_fourth_level_at_tenth`, `fourth_level_iff`, `fourth_level_threshold_a`, `four_level_ledger` | `[propext, Classical.choice, Quot.sound]` |

## 2. What is proved

Theorems per part: A 28, B 18, C 7, D 21, E 13, F 26, G 7.

### Target 1: fractional row-order covers, the exact debt rule, and F1 as a theorem

**Model.**
* An order serves row `x` in slice `S` when `x` lies in the longest prefix of the order inside `S` (`Serves`).
* A fractional cover is a list of weighted orders. The orders are fixed before the column and do not adapt to it.
* Coverage is `Cover.cov`, and feasibility is `Feasible`. The price is `θ = max(1, total)` (`Cover.price`).
* The sweep (`sweep`, `SweepState.step`) adds `ω` to the debt of every available row on which a list of weight `ω` failed. It then omits, from all later lists, every row whose debt triggers the drop rule.

**Order and cover lemmas**

* `Serves.filter`: prefix containment. Restricting an order to a pool keeps every served pool row served, so saved proposals remain active.
* `idxOf_lt_of_serves`: the crossing lemma. A served row precedes every row of the order outside the slice.
* `not_serves_both`: one order never serves two demands whose crosses both fail.
* `Cover.sum_cov_le` and `Feasible.card_le`: the LP dual bound `|D| ≤ s · total`, when every order serves at most `s` demands.
* `Feasible.matching_le`: the fooling-set bound. An induced matching of `n` demands forces total weight `≥ n`.
* `rectCover_feasible` and `rectCover_total`: `ρ` rectangles inside the truth relation give a feasible cover of total `ρ`.
* `singletonCover_feasible`: every boundary's LP is feasible.
* `adaptive_collapse`: orders that may depend on the column make the price 1 for every demand system. The non-adaptive definition is therefore load-bearing.
* `equality_price` and `equality_upper`: row–column equality on `n` values has `θ = n` exactly.

**Cyclic triangle of Loop 5**

* `tri_fractional_price`: the fractional price is exactly `3/2`. A feasible cover attains it, and every feasible cover of any orders, permutations or not, has total `≥ 3/2`.
* `tri_integral_price`: the integral price is `2`.

**Exact debt accounting**

* `step_total_debt` is exact per list: total debt grows by `ω · |failures among available rows|`.
* `omitted_le_debt`: under any sound drop rule, `#omitted ≤ Σ debt ≤ Σ ω·|fail|`. There is no rounding.
* `triangle_zero_gap` shows the bound is attained. When every chart fails everywhere, 3 rows are omitted and the total debt is 3, all with weight `1/2`.

**Demand lemma**

* `demand_lemma`: if the rule fires at every debt `≥ 1`, then any row still available after the sweep has, for each serving family of weight `≥ 1`, some serving list that proposed there.

**F1 as a formal theorem**

* `exact_debt_rule_iff`: on one-row instances with nonnegative weights, the demand lemma and the omission bound **both** hold for every instance if and only if, for all `d ≥ 0`, `drop d ↔ 1 ≤ d`.
  * `exact_rule_sufficient` gives sufficiency for arbitrary row types.
  * `exact_rule_necessary` gives the converse with explicit one-row counterexamples.
  * So the 66N rule is not merely sufficient; it is the **unique** valid rule on nonnegative debts. `strictDrop_not_exact` is the corollary for `debt > 1`.
* `strict_rule_breaks_coverage` uses the concrete cyclic-triangle model with a subsequent witness version.
  * In this model, row 0 fails on both of its serving charts, 0 and 2.
  * Under `debt > 1`, the row reaches debt exactly 1 and stays available. Its demand has coverage exactly 1, and `¬ DemandLemma strictDrop …` holds.
* `triangle_mask_census`: the paper rule passes the coverage step on **all 512** failure masks. The strict rule fails on **exactly 169/512**, which matches referee check R4 exactly.

### Target 2: the unchanged 65N family compiles in polynomial size, with θ tracked

**Stored SP with exact store truth**

* `storeTrue_iff_promise`: the nonlinear promise (11), `Σ_u min(0, u) ≥ 0`, is exactly store truth.
* `split_transfer`: at an integral split whose children keep a subset of the parent's occurrences plus their own answer, the child selected by the actual answer is true. Integrality makes the split exhaustive.
* `leaf_falsifies`: if a nonnegative identity for a leaf equals `-1`, the named input is falsified on the leaf's store truth.

**Compilation with one outer cell**

* `StoredSP.compile` turns any stored-SP DAG into a callable boundary. A version's predicate is its exact store truth, and its local routine is its own test followed by a transfer to the answer child.
* The boundary field `transfer_ok` is proved there: every transfer goes to a strictly earlier and provably true child.
* `StoredSP.compile_fail_sound`: every reached output names a falsified input.
* `StoredSP.compile_weight_le` keeps θ explicit for **any** stored SP: **`W = c Σ_j θ_j cost_j ≤ 2c² Σ_j θ_j`**.
* `one_cell_W` identifies the one-cell functional.

**65N store census**

* `Occ` lists the store kinds:
  * bit answers;
  * negated literal sums (`-D` and the endpoint sum `-g_i`);
  * arbitrary integer slacks of **one** control pair (`u`, `t`, the extreme answers, the late `a` split, and the mismatch slacks (6)).
* `Occ.truth_iff` and `store_census`: a store whose occurrences read at most one control pair has truth equal to literal fixings intersected with a pattern set on that pair. This is the table requested in referee finding F5.
* `extreme_contradictions` and `late_mismatch` verify (5) and (6) by `ring`.
* `aggregate_truth`: `-D ≥ 0` is the conjunction of the falsifying answers.

**Two orders under every bipartition**

* `Shape.truth_iff_rect`: under **any** bipartition `Bipart`, with each raw variable read from its own side (restricted one-hot products are instances), the truth is a union of two rectangles indexed by the first control bit.
* `Shape.two_orders`: two orders with rectangle rows first give a feasible cover of total 2, so `θ ≤ 2`.
* `Shape.slice_factor`: at most four distinct column slices, matching the manuscript's "four".
* `Shape.split_diagonal_two`: a live split diagonal forces `θ ≥ 2` for *fractional* covers too, so `θ = 2` exactly.

**Compilation bound**

* `Family65N.pricing` and `Family65N.compile_bound`: every 65N store gets two orders, and **`W_h ≤ 2c_h² Σ_j θ_j ≤ 4 c_h² S_h`**.

### Target 3: the conditional bound (9), the ledger (2), volume (8), and tube removal

**Functional (9)**

* `LTree.cost_eq_sum`, `OTree.W_eq_sum` and `functional9_eq` prove that the recursive weights equal `Σ_ℓ c^(d_ℓ+1) Σ_j θ_ℓj Σ_o c^(d_ℓjo)`.

**Conditional lower bound (9)**

* `functional9_lower_bound` and `functional9_lower_bound_sum` conclude **`(m/r)^k ≤ W`**.
* Explicit hypotheses:
  * the product step `PoolSystem.ProductStep`, covering the agreement property, maximizing fibers and the fixed-map estimate;
  * the `LeafEstimates` at every leaf:
    * `failBound` (spread/maximizing-fiber);
    * `witness` (full start plus fixed-map estimate, conditional on fewer than `|P|/c` omissions);
    * `noOutput` and `noLabels` (fixed-map estimate at outcomes).
* Proved inside:
  * the root comparison `|X| = m^k` against `W r^k`;
  * `outer_descent` and `local_descent`;
  * `failure_pricing`, which shows the weighted failures are at most `ρ Σ_j θ_j cost_j` with fractional weights;
  * `sweep_out_card_lt`, which proves that fewer than `|P|/c` rows are omitted, and so *discharges* the witness precondition;
  * `coverage_upTo`, which shows a version's coverage within the version-ordered sweep equals its own cover's coverage;
  * `leaf_step`: the demand lemma, applied to the sweep before the witness version, turns every transfer outcome into colliding labels.
* Covers are fractional and non-adaptive, and nothing is rounded. Pools are row-by-column products with nonempty column families, so the `noLabels` hypothesis cannot be satisfied trivially by empty pools.

**Ledger (2)**

* `ratio_le` and `ratio_tight`: all three ratios are `≤ 7/13` for `ν ≤ 1/10`, and the first attains it.
  * Lean found that `ν ≥ 0` is unnecessary: the linter flagged it unused.
* `price_ledger`: `4 + ν + Σ prices < 4 + ν + (7/13)(a + 1/8) < a − 3` for all `a ≥ 16`.
* `ledger_a16_max`: the `a = 16` maximum over all preterminal counts is **`127/10`**, attained at `(4, 0, 1)`. This matches the probe.
* `T3_integral_iff` (F2): `T_3 = G^(1/2)` is an integer **iff** `q = 2^e` with `e` even, that is iff `q` is a power of 4.

**Levels and strip (7)**

* `level_tail_bound`: the tail after level `i` is at most `α_i/T_i`, for **any number** of later levels and adversarial bounded coefficients.
* `strip_seven` and `level_order_serves`: the `⌊Tz⌋` order serves its block inside the designated sign, and every unserved row lies in `−1/T ≤ z − h < 2/T`.

**Volume (8)**

* `volume_bound`: a nonsingular integer minor (`det ≠ 0`, via `mulVec_injective_of_det`) bounds the charge-ordered dot-product events by `∏ N_j`.
  * The intervals may depend on earlier dots, which is the shear.
  * It holds for **any length `l`**.
* `volume_probability` gives the form `∏ (3P_0/T_j + 1/L)`.
* `step_factor` gives the form `(3P_0+1)/T_j`.
* `collinear_breaks_product` and `collinear_general` are the collinearity failure control: `3/16` against `9/256`.

**Tube removal, 65W → 66N**

* `choose_alternating` and `exact_agreement`: the exact inclusion–exclusion (5), stated for any finite law.
* `tube_mass`: the per-node, per-history and total discard budgets are `1/(8tf)`, `1/(8t)` and `1/8`.
* `rounding_doubles`: rounding at most doubles the distance.
* `oneHot_distance`: squared one-hot distance equals twice the number of unequal symbols.
* `face_count`: `Σ_{i≤d} 2^i C(D,i) ≤ (2D+2)^(d+1)`.
* `diffuse_copies`: the adversarial check, `1/4` against `1/16`.

### Not formalized

These remain paper arguments:

* the probabilistic estimates of 56N and 58N, which are hypotheses of (9);
* the agreement property and the `2^B` slice cap, which are not modeled;
* the Carathéodory support bound and the log-loss inequality (10);
* Loop 1 extraction and the Loop 2 cut-law signal-law argument, except for the ledger;
* the asymptotic parameter estimates in (1).

The referee's tight count of three slices is not proved; the file proves four.

## 3. Round 68 Discovery

### (a) The exact condition on store-truth complexity θ

Lean closes the chain
`(m/r)^k ≤ W` (conditional (9)) and `W ≤ 2c² Σ_j θ_j` (unconditional, for **every** stored SP with exact store truth and one outer cell).

`size_from_theta` gives **`S ≥ (m/r)^k / (2c² θ*)`** with `θ* = max_j θ(T_j)`. Since `(m/r)^k = q^{(a−3−o(1))k}`:

> **Necessary and sufficient, within this compile route:** `Σ_j θ(T_j) ≤ S · q^{o(k)}`. In the uniform form this is `θ* = q^{o(k)}`. Exactly then does the fractional row-order bound become an unrestricted stored-SP size bound `S ≥ q^{(a−3−o(1))k}`.

Lean pins θ between two combinatorial invariants of the store-truth relation `T ⊆ X × Y` (`theta_sandwich`):

**induced-matching (fooling-set) number of `T` ≤ θ(T) ≤ rectangle-cover number of `T`.**

* **Necessary.** No store's truth may contain an induced matching of `q^{Ω(k)}` demanded points. A single row-integer = column-integer test on `n` common values already has `θ = n` exactly (`equality_price`), at width two.
* **Sufficient.** Every store's truth is covered by `q^{o(k)}` rectangles. For 65N stores the cover number is `2` under every bipartition.
* **Non-adaptivity is the whole content.** Column-adaptive orders give `θ ≡ 1` (`adaptive_collapse`). Any relaxation that lets orders read the column destroys the bound.
* **Exact rule.** The pricing is exact only with the debt rule `≥ 1` (`exact_debt_rule_iff`). Fractional θ enters the omission count with zero rounding gap (`triangle_zero_gap`), so no integrality slack can be borrowed.

For arbitrary width, the unformalized slice cap still adds a second requirement. Exact truth at width `w` has up to `(U+1)^w` slices, so stores wider than about `B/log(U+1)` need a coarser callable predicate. Their θ must then be measured against that predicate instead of exact truth.

### (b) Breaking the three-layer transversality cap on width-two `R(CP)`

The cap does **not** come from the volume argument or the tail argument. `volume_bound` holds for any number of charged dots whenever the minor is nonsingular, and `level_tail_bound` holds for any number of levels. The only place where "3" is forced is the **7/13 price ledger**:

* `no_fourth_level_at_tenth`: at `a = 16` (`ν = 1/10`) **no** four-level chain `4 > λ₂ > λ₃ > λ₄` passes all four ratio tests, even with `λ₂, λ₃, λ₄` freely re-optimized.
* `fourth_level_iff`: a fourth level can be appended to the 66N table `(4, 2, 1/2)` **if and only if `ν ≤ 49/1138`**. The minimal choice is `λ₄ = 33ν/7`.
* `fourth_level_threshold_a`: with `ν = 1/s` and `s = ⌊(a+3)/2⌋ + 1`, this holds **exactly for `a ≥ 43`**.
* `four_level_ledger`: for `ν ≤ 1/24`, which covers every `a ≥ 43`, the table **`λ = (4, 2, 1/2, 1/5)`** passes all four ratios `≤ 7/13` and keeps the (2) margin `4 + ν + Σ prices < a − 3`.
* Transversality itself stays necessary. `collinear_breaks_product` shows that a repeated level gives `p > p²`, so the four level spans must form a direct sum.

**Sharpest finding.** The three-layer cap is a small-`a` ledger artifact. For `a ≥ 43`, Loop 4 can carry a fourth transverse shared-score layer with `T_4 = G^{1/5}`. The proved pieces carry over unchanged:

* the volume bound;
* the tail bound;
* the strip (7);
* the ledger.

What remains is a paper check of the Loop 1 union bound, which goes from `3^t` to `4^t` with stage cap `t = ⌈(a + 1/8)/(1/5 − ν)⌉`. That is the Round 68 target for refining shared scores to four transverse levels.
