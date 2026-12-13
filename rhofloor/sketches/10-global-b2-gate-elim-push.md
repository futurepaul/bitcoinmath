# Sketch 10 — Wave 20 Moonshot Lane 2A: Global Multi-Layer `B_2` / `U_2` Gate-Elimination Push #9

## 1. Executive Summary & Concrete Record Scorecard

Wave 20 Lane 2A pushes **every single concrete single-key Bitcoin `secp256k1` circuit lower bound** strictly past Push #8 (`ConcreteCircuitPush8.lean`), `CurveCheckPush6.lean`, `NearP16Cert.lean`, and `TC0FunnelFloor.lean`, using **zero new 256-bit EC witness certificates** and **reusing pre-compiled `Low16Cert + Low18Cert1..3` + `Push8Cert`**:

| Benchmark | Model / Metric | Previous Record | **New Push #9 Record** | Improvement |
|---|---|---:|---:|---:|
| Exact 256-bit `secp256k1` ECDLP (`SolvesSecpExactB2`) | Full `B_2` size | `516` (`2n + 4`) | **`518`** (`2n + 6`) | **`+2` full-`B_2` gates** |
| Exact 256-bit `secp256k1` ECDLP (`SolvesSecpExact`) | Raw `U_2` binary (`total`) | `783` (`784`) | **`785` (`786`)** | **`+2` `U_2` gates** |
| Exact 256-bit `secp256k1` ECDLP (`TC0FunnelFloor` upgrade) | `XOR`-budget tradeoff | `783 ≤ N + 3L` / `783 ≤ size + 2L` | **`785 ≤ N + 3L` / `785 ≤ size + 2L`** | **`+2` tradeoff floor** |
| 256-bit Curve Check (`isValidSecpXBool`) | Full `B_2` size | `268` | **`272`** | **`+4` full-`B_2` gates** |
| 256-bit Curve Check (`isValidSecpXBool`) | Raw `U_2` binary (`total`) | `275` (`283`) | **`280` (`288`)** | **`+5` `U_2` gates** |
| 256-bit Curve Check (`isValidSecpXBool`) | `anfDegree` / `exactRealDeg` | `17` / `17` | **`18` / `18`** | **`+1` degree** |
| 256-bit Curve Check (`isValidSecpXBool`) | Full `B_2` `nonlinearGateCount` | `16` | **`17`** | **`+1` nonlinear gate** |

All empirical sweeps and witness audits are implemented in the 32-core std-only Rust subcommand `push9-miner` (`tools/rhofloor-miner/src/push9_miner.rs`, completing in **~217 ms** on 32 cores with `< 5 MB` RAM; results in `sketches/push9-results.md`), and every headline theorem is formalized in `RhoFloor/ConcreteCircuitPush9.lean`.

---

## 2. Lever 1 — Unified `(3, 2; 6)` Weighted Full-`B_2` Gate Elimination on `Low18` (`isValidSecpXBool`)

### 2.1 Why Push #6 Capped at `268` (`B_2`) and `275 / 283` (`U_2`)
`CurveCheckPush6.lean` worked on `NearP` subcubes of dimension `m = 16` (`240 + (2·16 - 4) = 268` in `B_2` via unweighted `HasExQ23DownTo 4`) and `m = 15` (`241 + (3·15 - 2·5 - 1) = 275` binary / `283` total in `U_2` via `HasU2ElimTo 5`, which also required `NoTwoDrops`). Meanwhile, `Low16Cert` + `Low18Cert1..3` ALREADY certify the full `2^18 = 262,144`-bit truth table of `isValidSecpXBool` on `[0, 262143]`.

### 2.2 The General `(3, 2; 6)` Weighted Gate-Elimination Theorem (`HasAllQ23DownTo r`)
Assign weight **`3`** to every linear (`XOR`/`XNOR`) gate and weight **`2`** to every nonlinear (`AND`-type) gate:
$$W_{3,2}(C) := 3 \cdot \mathrm{linearGateCount}(C) + 2 \cdot \mathrm{nonlinearGateCount}(C).$$

**Theorem (Weighted `(3, 2; 6)` Gate Elimination):** Let `r ≥ 3` and let `f : (Fin n → Bool) → Bool` satisfy `HasAllQ23DownTo r f` (every constant restriction of `f` down to `r` variables satisfies `HasQ23`). Then every `B2Circuit n 1` computing `xor b (f x)` satisfies:
$$6 \cdot (n - r) + 2 \cdot r \;\le\; 3 \cdot C.\mathrm{linearGateCount} + 2 \cdot C.\mathrm{nonlinearGateCount}.$$

**Proof (purely 1-variable constant restrictions — zero `MOD_3`, zero affine substitutions, zero `NoTwoDrops`):**
Induct on `n` (outer) and `C.size` (inner), after normalizing (`left ≠ right`, all essential ops) and deleting dead gates (`b2_exists_deleteDeadGate`):
- **Base case (`n = r`):** Since `HasQ23 f` holds on `r ≥ 3` variables, every input is depended on and the first gate `g₀` has a fanout-`≥ 2` input, giving `r ≤ C.size` and therefore `2 * r ≤ W_{3,2}(C)`.
- **Case 1 (`∃ i` with `fanout(i) ≥ 3`):** Restrict `x_i := false`. At least `3` distinct essential gates are eliminated, each of weight `≥ 2`, removing weight `≥ 6`.
- **Case 2 (`∃ i` with `fanout(i) ≥ 2` reading distinct `g₁, g₂`, with `g₁` AND-type):**
  - *Subcase 2a:* `g₁` has another reader `h ≠ g₂`. Restrict `x_i := ctrl(g₁)` (controlling value of `g₁` on the side reading `i`). Then `g₁` becomes constant, eliminating `{g₁, g₂, h}` (`3` distinct gates, weight `≥ 6`).
  - *Subcase 2b:* `g₂` is the sole reader of `g₁`. Since `g₂` reads both `g₁` and `x_i` while `g₁` reads `x_i` and `w_other < g₁ < g₂`, replace `g₂` by a single gate `op'(x_i, w_other)` (weight `≤ 3`) and delete dead `g₁` (weight `2`). Total weight drops from `2 + w(g₂) ≥ 4` to `≤ 3`, and `C.size` drops by `1`; close by inner IH!
- **Case 3 (Cases 1 and 2 fail):** Every input has `fanout ≤ 2`, and every `fanout = 2` input feeds **only linear gates**. Look at top gate `g₀ = ⟨0, _⟩`, whose inputs are `x_{i₀}, x_{j₀}` (`i₀ ≠ j₀`). By `HasQ23`, at least one of `{i₀, j₀}` (say `i`) has another reader `g' ≠ g₀`. Both `g₀` and `g'` are linear (weight `3` each!). Restrict **`x_i := false`**: both `g₀` and `g'` are eliminated for weight `3 + 3 = 6`!

### 2.3 Exact `Low18` Audit & Simultaneous `B_2` + `U_2` + `ANF` Breakthroughs
Our 32-core Rust audit (`push9-miner`) on `Low18` (`[0, 262143]`) proved two remarkable exact facts:
1. **`popcount(Low18) = 131,075` (odd!)**: Since the top ANF monomial coefficient over `𝔽_2` is `popcount % 2 = 1`:
   - `HasANFDegreeAtLeast isValidSecpXBool 18` (`+1` past `17`)
   - `18 ≤ exactRealDeg isValidSecpXBool` (`+1` past `17`)
   - **`17 ≤ C.nonlinearGateCount`** on both `Low18` and full 256-bit `isValidSecpXBool` (`+1` past `16`).
2. **All `76,038,144` dim-6 subcubes of `Low18` satisfy `HasQ23` (`0` failures!)**: Certified in Lean's kernel via bit-parallel GMP `foldOrList` on the `2^18`-bit truth table (`HasAllQ23DownTo 6`).

Applying `(3, 2; 6)` to `Low18` (`n = 18, r = 6`) gives **`84 ≤ 3 * L + 2 * N`** on any `B2Circuit 18 1` computing `Low18` (obtained after fixing `238` top zeros via `b2_restrict_top_const_eliminates_ge`, which eliminates `≥ 238` gates):
- **Full `B_2`:** `3 * (L + N) = (3L + 2N) + N ≥ 84 + 17 = 101` ⇒ `34 ≤ C18.size` ⇒ **`238 + 34 = 272 ≤ C.size`** (`+4` past `268`!).
- **Raw `U_2` (`L = 0`):** `2 * N = 3·0 + 2*N ≥ 84` ⇒ `42 ≤ C18.size` ⇒ **`238 + 42 = 280 ≤ binaryGateCount C` / `288 ≤ C.size`** (`+5` past `275 / 283`!).

---

## 3. Lever 2 — Global Coordination-Core Tightening on Exact 256-Bit `secp256k1` ECDLP (`518` Full `B_2`, `785 / 786` Raw `U_2`)

### 3.1 Root Bottlenecks of `ConcreteCircuitPush8.lean`
In `ConcreteCircuitPush8.lean`, the `U_2` proof (`part2_arith_contra_p8`) failed at `B = 15` (`784`) with `val = 286` at `(R1 = 1, U = 14)` because `Z_4 + L_00` jumped from `C(U, 2) = 91` to `U*(U - 1) = 182` the instant `R_1 ≥ 1`. Meanwhile, the full-`B_2` proof (`part3_arith_contra_p8`) failed at `B_full = 4` (`517`, `sum ≤ 8`) with `val = 347` because:
1. `Z_4 + L_00` (`≤ U*(U - 1)`) and `FL_UU` (`≤ C(U, 2)`) were bounded separately (`1.5 * U*(U - 1)` total!).
2. `B_coll2` (`≤ P_all + P_opp`), `L_1A1A` (`≤ P_opp`), and `FL_SS` (`≤ P_opp`) were bounded separately (`P_all + 3*P_opp` total!), and `S_opp_coll ≤ 2*R_1` was maximized independently from `P_all ≤ R_1*(R_1+1)/2` even though those maxima occur on opposite partitions (`R_1` size-2 fibers vs. 1 size-`(R_1+1)` fiber)!
3. Ten separate linear-in-`U` gate buckets (`A_MM_U, L_pb_U, A_MN_1L_U, A_NN_1L_U, F_1L, B_e0, L_U, FL_SU, FL_PU, U`) were summed independently (`26 * U` in `full_entropy_cut`!), ignoring cross-bucket exclusivity on a shared `e ∈ U`!
4. Minor structural slacks: `A_MM ≤ 2*R_1 + U` instead of `R_1 + U`; `+ 6` instead of explicit `+ I_2L` in `hsum`; `K2 = 0 ⇒ A_NN_hi = 0` omitted in `part3`; and `I_0L` counted `3×` across pairwise-disjoint `Z_MN, P_NN, F_L`.

### 3.2 Five Clean `Push8Cert`-Only Theorems Lifting `U_2 → 785/786` and `B_2 → 518`

1. **Exact `A_MM` Fiber-Minimum Bound (`A_MM.card ≤ R_1 + U.card`):**
   Split `A_MM` by coordinate fiber `a ∈ S_1A.image coordOf`. Whenever `A_MM` saturates fiber `a` (`|L_MM(a)| = |S_1A(a)|`), the minimum-index gate `v_min ∈ L_MM(a) ∪ R_MM(a)` cannot have `wOf v_min ∈ I_1A(a)` (since `wOf v_min < v_min`), hence `wOf v_min ∈ U`, injecting into `U` across saturated coordinates (`all16`!). All other `|L_MM(a)| - 1 ≤ |S_1A(a)| - 1` gates charge to `R_1`.

2. **Universal Double-Counted Mantel Theorem (`2 * (|E₁| + |E₂|) ≤ |V|²`):**
   On any vertex set `V` (either `U` or a colliding fiber `fib(a) ⊆ S_1A`), let `E₁` be pairs in `V` hit by `A_MN_0A ∪ A_NN_hi_0A ∪ F_0A`, and let `E₂ ⊆ E₁` be pairs hit twice by `A_MN_0A`.
   - Every double-counted pair `p ∈ E₂` has two `Type N` `A_MN_0A` gates `{g₁, g₂}` sharing a colliding coordinate `a(p)` with opposite polarities `cIn(g₁) = !cIn(g₂)` and differing on at least one endpoint (`all4`/`all8`).
   - `A_MN_0A`, `A_NN_hi_0A`, and `F_0A` are pairwise pair-disjoint (`amn_ann_same_pair_false` + `all8`/`all16`/`two_out_coord`).
   - **Triangle-Exclusion Lemma:** No two incident edges `uv, uw ∈ E₂` can have their third edge `vw ∈ E₁` (proved across all cases `a(uv) ≠ a(uw)` and `a(uv) = a(uw)` for `r ∈ A_MN_0A ∪ A_NN_hi_0A ∪ F_0A` using strictly `all8`, `all16`, `two_out_coord`!).
   - **10-line Induction on `|V|`:** If `E₂ = ∅`, `2|E₁| ≤ |V|(|V|-1) ≤ |V|²`. Otherwise pick `uv ∈ E₂` and delete `{u, v}`: for every `w ∈ V \ {u, v}`, `uw ∈ E₂ ⇒ vw ∉ E₁` and `vw ∈ E₂ ⇒ uw ∉ E₁`, so each `w` contributes `≤ 2` to `|E₁| + |E₂|`, plus `2` for `uv`. Hence `2(|E₁| + |E₂|) ≤ (|V| - 2)² + 4|V| - 4 = |V|²`!
   - **Dual Payoff:**
     - On `P_U`: `Z_4 + TL_00 + FL_UU ≤ (if R_1 = 0 then U*(U-1)/2 else U²/2)` (cuts `U*(U-1)` by 2× in `U_2`, and `1.5*U*(U-1)` by 3× in `B_2`!).
     - On every colliding fiber `fib(a)` of size `f_a`: `B_coll2(a) + TL_1A1A(a) + FL_SS(a) ≤ ⌊f_a² / 2⌋`!

3. **Convex-Quadratic Fiber Endpoint Bound:**
   For every weight `W : ℕ` and colliding fibers of sizes `f_j = d_j + 1 ≥ 2` with `∑_{j=1}^k d_j = R_1 ≥ 1`:
   $$2 \cdot \sum_{j=1}^k \Big(\lfloor f_j^2 / 2 \rfloor + W \cdot f_j\Big) \;\le\; \max\big((R_1 + 1)^2 + 2W(R_1 + 1),\; 4 R_1 + 4 W R_1\big).$$
   Proof: `∑ d_j² ≤ (R_1 - k + 1)² + (k - 1)`, yielding an upward-opening quadratic in `k ∈ [1, R_1]` maximized at an endpoint `k = 1` or `k = R_1`. Applied with `W = 1 + U` in `U_2` and `W = 2 + U` in `B_2`, this simultaneously bounds `B_coll2 + TL_1A1A (+ FL_SS) + B_coll1 + B_opp (+ A_MN_1L_S)` without any fake cross-partition slack!

4. **Joint Per-`e ∈ U` Exclusivity (`B_e0 + L_e0 ≤ 4 * U` in `U_2`, and Full 9-Bucket `w(e) ≤ if K2 = 0 then max(10, 6 + 4*K1) else max(10, 10 + 4*K1 + 2*K2)` in `B_2`):**
   - In `U_2`: every gate in `L_e0(e, ce)` forces `e = !ce` using **0 coordinates**, killing all of `B_e0(e, !ce)` (`all8`/`two_out_coord`), yielding `B_e0(e) + L_e0(e) ≤ 4` for every `e ∈ U` with **zero exceptions**.
   - In `B_2`: every gate in `A_MM_U(e) ∪ F_1L(e) ∪ A_MN_1L_U(e) ∪ A_NN_1L_U(e) ∪ L_pb_U(e)` forces `e` to **both** `true` and `false` using `≤ 1` output and `≤ 2` coordinates: `F_1L(e)` kills all other buckets except `L_e0(e) ≤ 2` (`w(e) ≤ 6 ≤ 10`); `A_MN_1L_U(e)` and `A_NN_1L_U(e)` kill each other plus `A_MM_U, L_pb_U, L_e0, FL_SU, FL_PU` (`w(e) ≤ 2 + 2·4 = 10`); `A_MM_U(e)` kills `L_e0, FL_SU, FL_PU` and caps `L_pb_U(e) ≤ 1` (`w(e) ≤ 1 + 1 + 8 = 10`); and `L_pb_U(e)` kills `L_e0, FL_SU, FL_PU` (`w(e) ≤ 2 + 8 = 10`). When all five are empty, any witness in `L_e0(e) ∪ FL_SU(e) ∪ FL_PU(e)` kills half of `B_e0(e)` (`B_e0(e) ≤ 2`), yielding `w(e) ≤ 6 + 4*K1` when `K2 = 0` (`L_e0 = ∅`) and `w(e) ≤ 10 + 4*K1 + 2*K2` when `K2 ≥ 1` — refuting all `R1 + K1 + K2 + U + I2L + I0L ≤ 10` with worst value **`254 < 256`** at `(4, 0, 0, 6, 0, 0)`!

5. **Disjoint `I_0L` + Explicit `I_2L` + `K2 = 0 ⇒ A_NN_hi = 0`:**
   Because `Z_MN`, `P_NN`, and `F_L` are pairwise disjoint subsets of `I`, `A_MN_0L + A_NN_0L + F_0L ≤ I_0L` (saving `4 * I_0L` in `full_entropy_cut`).

### 3.3 Exact Push #9 Records & Upgraded `TC0FunnelFloor` Tradeoff
- **Raw `U_2` (`P9-U2-Clean`):** Refutes all `B ≤ 16` (`worst < 256`) ⇒ **`785 ≤ binaryGateCount C` / `786 ≤ C.size`** (`+2` past `783 / 784`).
- **Upgraded `TC0FunnelFloor` `XOR`-Budget Tradeoff:** Substituting `785 ≤ binaryGateCount` directly into `TC0FunnelFloor`'s `XOR → 3·AND` expansion yields **`785 ≤ C.nonlinearGateCount + 3 * C.linearGateCount`** and **`785 ≤ C.size + 2 * C.linearGateCount`** (`+2` past `783`).
- **Full `B_2` (`P9-B2-Clean-Cons`):** Refutes all `B_full ≤ 5` (`sum ≤ 10`, `worst < 256`) ⇒ **`518 ≤ C.size`** (`2n + 6`, `+2` past `516`).

---

## 4. Honest Bottleneck Analysis & Road Beyond Push #9

1. **Next `U_2` Wall (`B = 17` → `786/787` and `B = 19` → `788/789`):**
   `P9-U2-Clean` first breaks at `B = 17` (`val = 277` at `(R1 = 5, U = 12)`), driven by the unreduced `B_opp ≤ S_opp_coll * U` cross-term. As shown in `sketches/push9-results.md`, eliminating `B_opp` via `wOf(y)` classification lifts `U_2` to `786–787` (`B = 17–18`), where `(R1 = 0, U = 19)` hits `val = 266` (`19*18/2 + 5*19 = 266`). Pushing past `788` requires a genuinely new lever on the `U`-only regime (`Z_4 ≤ U*(U-1)/2` with `R1 = 0`), such as bounding `|I_2|` consumers against `|U|` (noting `mMN` cannot reach `I_2A` in `1` or `2` `S_1A` hops by `all16`/`all32`).
2. **Next Full-`B_2` Wall (`B_full = 6` → `519`):**
   `P9-B2-Clean-Cons` first breaks at `B_full = 6` (`sum ≤ 12`, `val = 336` at `(R1 = 4, U = 8)`), again driven by `2 * B_opp` (`2 * S_opp_coll * U`) plus the `2 * B_full` factor in `c1_slack`. Removing the factor-2 dilution on `I_2L`/`I_0L` or reducing `B_opp` pushes `B_2` to `519–520`.
3. **Full `B_2` Depth `≥ 4` (`secp256k1_exact_b2_depth_ge_4`):**
   Depth-3 `XOR`-root cones of shape `((x_a ⊕ x_b) ∧ (x_c ⊕ x_d)) ⊕ affine` span `C(512, 4) ≈ 2.8 × 10^9` 4-tuples, which cannot be brute-force refuted by a kernel dual-vector pool; breaking depth 3 requires a genuine algebraic `𝔽_2`-bilinear-rank or Gowers-`U^3` lower bound on `secp256k1` scalar bits.

---

## 5. Verified Lean 4 Theorem Index (`RhoFloor/ConcreteCircuitPush9.lean`)

- **Part 1 — `Low18` Curve-Check (`isValidSecpXBool`) & Unified `(3, 2; 6)` Weighted Gate Elimination:**
  - `secp256k1_low18_anfDegree_ge_18`, `secp256k1_low18_b2_nonlinear_ge_17`
  - `secp256k1_isValidSecpX_anfDegree_ge_18`, `secp256k1_isValidSecpX_exactRealDeg_ge_18`, `secp256k1_isValidSecpX_b2_nonlinear_ge_17`
  - `b2_weighted32_ge_of_hasAllQ23DownTo`, `secp256k1_low18_hasAllQ23DownTo_6`, `secp256k1_low18_b2_weighted32_ge_84`
  - `secp256k1_isValidSecpX_b2_size_ge_272`, `secp256k1_isValidSecpX_b2_allAnd_size_ge_280`
  - `secp256k1_isValidSecpX_u2_binaryGateCount_ge_280`, `secp256k1_isValidSecpX_u2_size_ge_288`
  - `secp256k1_isValidSecpX_b2_full_profile_v4` (`272 ≤ C.size ∧ 8 ≤ C.depth ∧ 17 ≤ C.nonlinearGateCount`)
- **Part 2 — Exact 256-Bit `secp256k1` ECDLP Raw `U_2` & Zero-Linear `B_2` (`785` / `786`):**
  - `secp256k1_exact_b2_sym_allAnd_size_ge_785`, `secp256k1_exact_b2_noLinear_size_ge_785`
  - `secp256k1_exact_u2_binaryGateCount_ge_785`, `secp256k1_exact_u2_size_ge_786`
- **Part 3 — Exact 256-Bit `secp256k1` ECDLP Full `B_2` (`518`) & `TC0FunnelFloor` Upgrade v2:**
  - `secp256k1_exact_b2_sym_size_ge_518`, `secp256k1_exact_b2_size_ge_518`
  - `secp256k1_exact_b2_xor_budget_tradeoff_v2`, `secp256k1_small_b2_must_recruit_xor_v2`
