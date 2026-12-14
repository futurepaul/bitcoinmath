# Track 31 Lean 4 Formalization Status (Upgrade C12 `𝔽₄`-Sound `Res(⊕)` + Track 20 Sheet Covers, Exact `Q_5` Linear Cover `= 20` & Unconditional All-Affine `≥ 2^{2k} + 3`, & Exact `minAvoidCodim(3, 4, K) = 4`)

**Formalization file:** [`RhoFloor/Frontier/Track31.lean`](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean) (`5,876` lines `< 6,000`, `182` declarations: `37` public `theorem`s, `9` public `lemma`s, `16` public `def`s, `2` public `structure`s, `2` public `inductive`s, `12` `instance`s, `20` private `def`s, `84` private `lemma`s)

**Verification command & result:**
```bash
cd /home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 \
  env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track31
# Exit code: 0 — Build completed successfully (6373 jobs), ZERO errors, ZERO warnings.
```

**Integrity & Import Audit:**
- **Zero-Shard / Lightweight Import Rule:** Imports ONLY **1** `RhoFloor` module and Mathlib4:
  - `public import RhoFloor.Frontier.Track20`
  - `public import Mathlib.Algebra.MvPolynomial.Basic`
  - Zero Era-1/2 shards and zero `Track5` import (`F4` and `K`-sound `Res(⊕)` seam conservation are ported cleanly and self-containedly in Section 1).
- **Forbidden Tokens (raw-file grep, including comments):**
  - `sorry`: **0**
  - `admit`: **0**
  - `axiom`: **0**
  - `native_decide`: **0**
  - `unsafe` / `implemented_by` / `@[extern` / `maxHeartbeats`: **0**
- **`set_option`:** ONLY strict type-hygiene options `set_option autoImplicit false` (L53) and `set_option relaxedAutoImplicit false` (L54); zero linter suppressions or heartbeat overrides.
- **Axiom Audit:** All **46/46** public declarations (`37` public `theorem`s + `9` public `lemma`s) were independently audited via `#print axioms` through guarded `lake env lean --stdin`; EVERY single declaration depends strictly on `⊆ [propext, Classical.choice, Quot.sound]`.
- **Executable Verification:** `python3 -W error -B rhofloor/sketches/frontier_tracks/track31_f4_res_xor_and_odd_sheet_covers/verify_track31.py` exited `0` (`ALL TRACK 31 CHECKS PASSED.`), independently verifying `Track31.lean` hygiene, `F4` field laws, direct parsing of `pg32SqCover33` covering all `1,296/1,296` points of `Q_3⁻¹(0)²`, odd-`b` hyperbolic arithmetic obstructions, exhaustive 262,143-pair `GL_3(𝔽₂)` trace surjectivity, and `(3, 4)` `𝔽₄` `Res(⊕)` parameter upgrades.

---

## 1. Master Index of Formalized Public Theorems (`37` Theorems Across 4 Sections)

### Section 1 — Self-Contained `𝔽₄` & Universal `K`-Sound `Res(⊕)` Seam Conservation (`12` Public Theorems)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `F4.card_eq_four` | [Track31.lean:L154](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L154) | `Fintype.card F4 = 4` for the self-contained 4-element field `F4 = {zero, one, omega, omega1}` with `Algebra (ZMod 2) F4`. |
| `[INFRA]` | `F4.omega_sq_add_omega_add_one` | [Track31.lean:L156](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L156) | `F4.omega ^ 2 + F4.omega + 1 = 0`. |
| `[INFRA]` | `F4.omega_ne_zero` | [Track31.lean:L159](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L159) | `F4.omega ≠ 0` (axiom-free). |
| `[INFRA]` | `F4.omega_ne_one` | [Track31.lean:L160](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L160) | `F4.omega ≠ 1` (axiom-free). |
| `[INFRA]` | `F4.omega1_sq_add_omega1_add_one` | [Track31.lean:L162](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L162) | `F4.omega1 ^ 2 + F4.omega1 + 1 = 0`. |
| `[INFRA]` | `sheet_mono_of_bool_sheet_mono` | [Track31.lean:L284](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L284) | Boolean sheet containment transfers faithfully to `K`-sheet containment over any `𝔽₂`-algebra field `K`. |
| `[INFRA]` | `leak_res_eq` | [Track31.lean:L395](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L395) | Exact `K`-leakage characterization for binary resolution steps. |
| `[INFRA]` | `leak_lin_eq` | [Track31.lean:L421](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L421) | Exact `K`-leakage characterization for linear combination (`Lin`) steps. |
| `[INFRA]` | `leak_sem2_eq` | [Track31.lean:L469](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L469) | Exact `K`-leakage characterization for binary semantic-linear (`Sem-Lin`) steps. |
| `[ADVANCE]` | `seam_conservation_cover` | [Track31.lean:L676](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L676) | **Universal `K`-Sound `Res(⊕)` Seam Conservation Law:** Every ghost point `z ∈ variety K F` in a `K`-sound `GhostRefutation` is captured by a leaking binary ghost step (`5`-rule + semantic weakening + `Sem-Lin`). |
| `[INFRA]` | `refutation_inputClauses_cover_bool` | [Track31.lean:L768](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L768) | Every `GhostRefutation`'s input clauses cover the entire Boolean cube `(Fin n → ZMod 2)`. |
| `[ADVANCE]` | `sheet_eq_affine_and_codim_invariance` | [Track31.lean:L843](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L843) | **Affine Sheet Representation & Base-Change Codimension Invariance:** Every nonempty `sheet K C` equals `z₀ + clauseDir K C`, with `n - finrank K (clauseDir K C) ≤ C.length` AND `finrank K (clauseDir K C) = finrank (ZMod 2) (clauseDir (ZMod 2) C)`. |

---

### Section 2 — `[FRONT A / UPGRADE C12]` Wiring Track 20 Sheet Covers Directly Into `𝔽₄`-Sound `Res(⊕)` (`10` Public Theorems)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `f4_hyperbolic_b3_exact_cover_20` | [Track31.lean:L1008](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1008) | **Exact `b = 3` Hyperbolic `𝔽₄` Sheet Cover (`= 20`):** `cover(Q_3⁻¹(0), 𝔽₄) = 4² + 4 = 20`, matching an explicit 20-sheet linear `3`-subspace witness (instantiating `Track20.hyperbolic_b3_exact_cover_general` at `K = F4`). |
| `[ADVANCE]` | `res_xor_f4_q3_seam_cover_ge_20` | [Track31.lean:L1034](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1034) | **Sharp `≥ 20` Binary-Step Lower Bound for Fiber-Confined `𝔽₄`-Sound `Res(⊕)`:** Any `𝔽₄`-sound `Res(⊕)` refutation whose projected variety contains `Q_3⁻¹(0)` and whose binary step sheets lie inside `Q_3⁻¹(0)` requires **at least `20`** active binary steps. |
| `[WALL]` | `res_xor_f4_q3_unconfined_wall` | [Track31.lean:L1078](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1078) | **Unconfined 1-Step Rim-Sealing Wall:** For the Boolean-UNSAT 7-variable system `F_3 = { Q_3(X_0..X_5), X_6² + X_6 + 1 }` (surjecting onto `Q_3⁻¹(0)` over `𝔽₄`), omitting fiber confinement permits a 3-line `𝔽₄`-sound `Res(⊕)` refutation with ONLY **1** binary step. |
| `[ADVANCE]` | `res_xor_f4_rect_matmul_unconditional_width_and_count` | [Track31.lean:L1265](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1265) | **Unconditional Rectangular `X * Yᵀ` `𝔽₄`-Sound `Res(⊕)` Width & Input Count (`2 ≤ m < b`):** Every nonempty `𝔽₄`-sound input clause for `rectMatmulUnsatPoly` has codimension & literal width `≥ b - m + 2`, and EVERY `GhostRefutation` uses **at least `2^{b - m + 2}`** input-clause lines unconditionally (via `Track20.matmul_surjective_of_codim_le_b_sub_m_add_one`). |
| `[ADVANCE]` | `res_xor_f4_rect_matmul_f4_cover_ge_four_pow` | [Track31.lean:L1346](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1346) | **Exponential `𝔽₄`-Domain Rectangular Cover Bound (`≥ 4^{b - m + 2}`):** Any `𝔽₄`-domain cover by linear clauses avoiding targets of `(X, Y) ↦ X * Yᵀ` (`2 ≤ m < b`) has size **at least `4^{b - m + 2}`**. |
| `[ADVANCE]` | `f4_matmul_m2_exact_threshold` | [Track31.lean:L1378](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1378) | **Exact `m = 2` `𝔽₄` Sharp Threshold (`≥ 4^b`):** For all `b ≥ 3`, `minAvoidCodim(2, b, 𝔽₄) = b`, giving exact sharp `𝔽₄`-domain avoiding cover threshold **`≥ 4^b`**. |
| `[ADVANCE]` | `affine_sheet_in_prod_decouples` | [Track31.lean:L1401](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1401) | **Coupled-Product Decoupling (Every Field `K`):** Any arbitrarily coupled affine sheet `z₀ + W ⊆ ∏_i S_i` is contained in the product of its coordinate projections `∏_i (z₀ i + W_i) ⊆ ∏_i S_i`. |
| `[ADVANCE]` | `hyperbolic_prod_cover_lb_general` | [Track31.lean:L1417](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1417) | **Exponential `t`-Block Tensorized Product Lower Bound (`|K| ≥ 3`):** Given single-block lower bound `L` for `Q_b⁻¹(0)`, EVERY (possibly coupled!) affine cover of `(Q_b⁻¹(0))^t` (`t ≥ 1`) has size **`≥ L · (|K|^{b - 1} + 1)^{t - 1}`**. |
| `[ADVANCE]` | `res_xor_f4_tblock_q3_seam_cover_ge` | [Track31.lean:L1561](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1561) | **Exponential `t`-Block `Q_3` `𝔽₄`-Sound `Res(⊕)` Seam Cover (`≥ 20 · 17^{t - 1}`):** Every fiber-confined `𝔽₄`-sound `Res(⊕)` refutation covering `(Q_3⁻¹(0))^t` requires **at least `20 · 17^{t - 1}`** active binary steps! |
| `[WALL]` | `hyperbolic_b3_prod_submultiplicative_wall_f2` | [Track31.lean:L1840](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1840) | **Strict Submultiplicativity Wall (`33 < 36 = 6²`):** Explicit kernel-verified 33-sheet product cover (`pg32SqCover33`, zero `native_decide`) of ALL `1,296` points of `Q_3⁻¹(0)² ⊆ (𝔽₂^6)²`, refuting naive exact multiplicativity `cover(S₁ × S₂) ≥ cover(S₁) · cover(S₂)`! |

---

### Section 3 — `[FRONT B1]` Odd-`b` Hyperbolic Zero-Fiber Covers (`Q_5` Linear `= 20`, Universal `𝔽_q`, & All-Affine `𝔽₂ ≥ 2^{2k} + 3`) (`11` Public Theorems)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `hyperbolic_max_ts_inter_parity` | [Track31.lean:L2148](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L2148) | **Hyperbolic Two-Family Intersection Parity (Every Field `K`, Including Char 2):** For any two maximal totally singular subspaces `W₁, W₂ ≤ K^b × K^b`, `finrank K (W₁ ⊓ W₂) ≡ b + finrank K (W₁ ⊓ W₀) + finrank K (W₂ ⊓ W₀) (mod 2)` (proved via even rank of alternating bilinear forms, zero Witt's theorem). |
| `[ADVANCE]` | `hyperbolic_odd_fq_linear_cover_ineq` | [Track31.lean:L2415](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L2415) | **Universal `𝔽_q` Odd-`b` Quadratic Linear-Cover Inequality:** Over EVERY finite field `𝔽_q` and every `k ≥ 1`, every linear cover of `Q_{2k+1}⁻¹(0)` satisfies `N(N - 2)(q - 1) ≤ 2(N - q^{2k})(N - q^{2k} - 1)(q^{2k+1} - 1)` (yielding `N ≥ q^{2k} + Ω(q^k)`). |
| `[ADVANCE]` | `hyperbolic_odd_fq_affine_cover_ineq` | [Track31.lean:L2544](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L2544) | **Universal `𝔽_q` (`q ≥ 3`) All-Affine Odd-`b` Quadratic Inequality:** Lifts the exact quadratic inequality to ALL affine covers via `Track20.hyperbolic_affine_sheet_lifts_to_linear`. |
| `[ADVANCE]` | `hyperbolic_b5_f3_cover_ge_88` | [Track31.lean:L2569](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L2569) | **Concrete `𝔽₃` `Q_5` Breakthrough (`≥ 88`):** Upgrades Track 20's `83` lower bound to **`≥ 88`**, narrowing `[83, 91] → [88, 91]`! |
| `[ADVANCE]` | `hyperbolic_b5_f4_cover_ge_267` | [Track31.lean:L2585](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L2585) | **Concrete `𝔽₄` `Q_5` Breakthrough (`≥ 267`):** Upgrades Track 20's `258` lower bound to **`≥ 267`**, narrowing `[258, 274] → [267, 274]`! |
| `[ADVANCE]` | `res_xor_f4_tblock_q5_seam_cover_ge` | [Track31.lean:L2599](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L2599) | **Exponential `t`-Block `Q_5` `𝔽₄`-Sound `Res(⊕)` Seam Cover (`≥ 267 · 257^{t - 1}`):** Combines `hyperbolic_b5_f4_cover_ge_267` with `hyperbolic_prod_cover_lb_general`. |
| `[ADVANCE]` | `ip_f2_b5_linear_cover_exact_20` | [Track31.lean:L3024](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L3024) | **Headline Exact Linear Cover Classification (`cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`):** Eliminates `N = 19` completely via concentration-subspace extraction `W*`, exact 4-case Diophantine reduction, and Fano-plane closure on `S_0 ⊆ W* \ {0}`, matching `Track20.ip_f2_b5_cover_le_20`! |
| `[ADVANCE]` | `hyperbolic_no_dim_b_sheet_in_nonzero_fiber` | [Track31.lean:L3436](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L3436) | Over EVERY field `K` and every `c ≠ 0`, NO `b`-dimensional affine sheet can lie in `Q_b⁻¹(c)` (sharp `dim ≤ b - 1` bound for nonzero fibers). |
| `[ADVANCE]` | `ip_f2_odd_affine_cover_ge_2pow2k_add_3` | [Track31.lean:L3974](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L3974) | **Unconditional All-Affine `𝔽₂` Odd-`b` Upgrade (`≥ 2^{2k} + 3`, All `k ≥ 2`):** Uses shift-isometry parity transfer, all-affine directional multiplicity ceiling `2^{b-1} + c(v) ≤ |I|`, and convex pair-weight bounds to eliminate `N = 2^{2k} + 2` unconditionally for ALL affine covers over `𝔽₂`! |
| `[ADVANCE]` | `ip_f2_b5_affine_cover_bracket_19_20` | [Track31.lean:L4373](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L4373) | **Tightened All-Affine `Q_5` Bracket (`[19, 20]`):** Narrows Track 20's `[18, 20]` bracket for `cover(Q_5⁻¹(0), 𝔽₂)` unconditionally to **`[19, 20]`**! |
| `[ADVANCE]` | `ip_f2_b5_full_cube_cover_bracket_50_51` | [Track31.lean:L4391](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L4391) | **Tightened Full 10-Bit Cube Bracket (`[50, 51]`):** Narrows Track 20's `[49, 51]` full-cube bracket for `cover(Q_5, 𝔽₂)` unconditionally to **`[50, 51]`**! |

---

### Section 4 — `[FRONT B2]` Closing Track 20's Rectangular `(3, 4)` Fence: Exact `minAvoidCodim(3, 4, K) = 4` Over EVERY Field `K` (`4` Public Theorems)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `matmul_34_surjective_of_codim_le_3` | [Track31.lean:L5622](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L5622) | **Headline Field-Universal Codim-3 Surjectivity for `(3, 4)` Rectangular `X * Yᵀ`:** Over **EVERY** field `K` (finite or infinite, arbitrary characteristic, including `𝔽₂` and `𝔽₄`), EVERY affine sheet `z₀ + W ⊆ (K^{3×4})²` with `finrank K W ≥ 21` (`codim ≤ 3`) maps **surjectively** onto `K^{3×3}` under `(X, Y) ↦ X * Yᵀ`! |
| `[ADVANCE]` | `matmul_34_exact_min_avoid_codim` | [Track31.lean:L5742](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L5742) | **Exact Classification `minAvoidCodim(3, 4, K) = 4` Over EVERY Field `K`:** Combines `matmul_34_surjective_of_codim_le_3` with `Track20.matmul_rect_zero_row_avoiding_witness` to close Track 20's `[3, 4]` gap completely with zero gap! |
| `[ADVANCE]` | `matmul_34_sheet_cover_lb` | [Track31.lean:L5755](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L5755) | **Upgraded Finite-Field `(3, 4)` Avoiding Sheet-Cover Bound (`≥ |K|^4`):** Every avoiding affine sheet cover of `(𝔽_q^{3×4})²` for `X * Yᵀ` has cardinality **`≥ q^4`** (beating Track 20's `q^3` by a full factor of `q`). |
| `[ADVANCE]` | `res_xor_f4_matmul_34_upgraded_lb` | [Track31.lean:L5795](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L5795) | **Upgraded `(3, 4)` `𝔽₄`-Sound `Res(⊕)` Lower Bounds:** Unconditionally upgrades `rectMatmulUnsatPoly (m = 3, b = 4)` over `𝔽₄` to input clause codim & width **`≥ 4`** (up from `3`), Boolean refutation input count **`≥ 16`** (up from `8`), and `𝔽₄`-domain cover **`≥ 256`** (`= 4^4`, up from `64`)! |

*(Additional `9` public helper lemmas: `evalLin_add` [L224](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L224), `evalLin_zero` [L230](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L230), `evalLin_add_right` [L234](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L234), `evalLin_smul_right` [L239](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L239), `sheet_nil` [L254](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L254), `sheet_cons` [L258](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L258), `sheet_append` [L263](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L263), `rectMatmulUnsatPoly_bool_unsat` [L1235](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1235), `rectMatmulUnsatPoly_f4_contains_fiber` [L1245](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean#L1245).)*

---

## 2. Honest `[ADVANCE]` + `[WALL]` Rim Summary & Remaining Open Fences

1. **Front A (Upgrade C12 — `𝔽₄`-Sound `Res(⊕)` + Track 20 Sheet Covers):**
   - **Closed `[ADVANCE]`s:** Zero-shard self-contained `𝔽₄` + `Res(⊕)` seam conservation; exact `Q_3⁻¹(0)` `𝔽₄` cover `= 20` and fiber-confined `≥ 20` binary-step lower bound; unconditional rectangular `X * Yᵀ` width `≥ b - m + 2`, Boolean input count `≥ 2^{b - m + 2}`, `𝔽₄`-domain cover `≥ 4^{b - m + 2}`, and exact `m = 2` sharp threshold `4^b`; exponential `t`-block tensorized bounds `≥ 20 · 17^{t - 1}` (`Q_3`) and `≥ 267 · 257^{t - 1}` (`Q_5`).
   - **Sealed `[WALL]`s:** (i) Without fiber confinement, `Q_3⁻¹(0)` admits a 3-line / 1-binary-step `𝔽₄`-sound refutation (`res_xor_f4_q3_unconfined_wall`); (ii) naive exact multiplicativity on `Q_3⁻¹(0)²` is false (`33 < 36 = 6²` via `pg32SqCover33`, `hyperbolic_b3_prod_submultiplicative_wall_f2`).
2. **Front B1 (Odd-`b` Hyperbolic Zero-Fiber & Full-Cube Covers):**
   - **Closed `[ADVANCE]`s:** Exact **`cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`** (`ip_f2_b5_linear_cover_exact_20`); unconditional all-affine `𝔽₂` bound **`≥ 2^{2k} + 3`** for all `k ≥ 2` narrowing `Q_5` to **`[19, 20]`** and full 10-bit cube to **`[50, 51]`**; universal `𝔽_q` quadratic bound `N(N-2)(q-1) ≤ 2(N-q^{2k})(N-q^{2k}-1)(q^{2k+1}-1)` upgrading `Q_5` over `𝔽₃` to **`[88, 91]`** and over `𝔽₄` to **`[267, 274]`**.
   - **Remaining open rim:** Ruling out (or constructing) a genuinely non-linear affine `N = 19` cover of `Q_5⁻¹(0)` over `𝔽₂` (closing `[19, 20]` and full-cube `[50, 51]` for non-linear affine sheets), and closing `[88, 91]` (`𝔽₃`) / `[267, 274]` (`𝔽₄`) at `b = 5`.
3. **Front B2 (Higher-Codimension Rectangular `X * Yᵀ`):**
   - **Closed `[ADVANCE]`:** Track 20's open `(3, 4)` fence `[3, 4]` is **100% closed** over EVERY field `K`: **`minAvoidCodim(3, 4, K) = 4`** (`matmul_34_exact_min_avoid_codim`), upgrading avoiding sheet covers to **`≥ |K|^4`** and `(3, 4)` `𝔽₄`-sound `Res(⊕)` to width `≥ 4`, Boolean input count `≥ 16`, and `𝔽₄`-domain cover `≥ 256` (`res_xor_f4_matmul_34_upgraded_lb`).
   - **Remaining open rim:** Determining the exact value of `minAvoidCodim(m, b, K)` for higher rectangular pairs such as `(3, 5)` (`∈ [4, 5]`), `(4, 5)` (`∈ [3, 5]`), and `(6, 7)` (`∈ [3, 6]`).

---

## 3. `#print axioms` Verification Output (`46/46` Public Theorems & Lemmas)

Verified directly against [`RhoFloor/Frontier/Track31.lean`](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/RhoFloor/Frontier/Track31.lean) via guarded `lake env lean --stdin` (exit code `0`):

```text
'RhoFloor.Frontier.Track31.F4.card_eq_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.F4.omega_sq_add_omega_add_one' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track31.F4.omega_ne_zero' does not depend on any axioms
'RhoFloor.Frontier.Track31.F4.omega_ne_one' does not depend on any axioms
'RhoFloor.Frontier.Track31.F4.omega1_sq_add_omega1_add_one' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track31.evalLin_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.evalLin_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.evalLin_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.evalLin_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.sheet_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.sheet_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.sheet_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.sheet_mono_of_bool_sheet_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.leak_res_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.leak_lin_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.leak_sem2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.seam_conservation_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.refutation_inputClauses_cover_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.sheet_eq_affine_and_codim_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.f4_hyperbolic_b3_exact_cover_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.res_xor_f4_q3_seam_cover_ge_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.res_xor_f4_q3_unconfined_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.rectMatmulUnsatPoly_bool_unsat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.rectMatmulUnsatPoly_f4_contains_fiber' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.res_xor_f4_rect_matmul_unconditional_width_and_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.res_xor_f4_rect_matmul_f4_cover_ge_four_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.f4_matmul_m2_exact_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.affine_sheet_in_prod_decouples' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track31.hyperbolic_prod_cover_lb_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.res_xor_f4_tblock_q3_seam_cover_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.hyperbolic_b3_prod_submultiplicative_wall_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.hyperbolic_max_ts_inter_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.hyperbolic_odd_fq_linear_cover_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.hyperbolic_odd_fq_affine_cover_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.hyperbolic_b5_f3_cover_ge_88' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.hyperbolic_b5_f4_cover_ge_267' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.res_xor_f4_tblock_q5_seam_cover_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.ip_f2_b5_linear_cover_exact_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.hyperbolic_no_dim_b_sheet_in_nonzero_fiber' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.ip_f2_odd_affine_cover_ge_2pow2k_add_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.ip_f2_b5_affine_cover_bracket_19_20' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.ip_f2_b5_full_cube_cover_bracket_50_51' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.matmul_34_surjective_of_codim_le_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.matmul_34_exact_min_avoid_codim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.matmul_34_sheet_cover_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track31.res_xor_f4_matmul_34_upgraded_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Supporting Research & Verification Artifacts

All executive notes, human-readable mathematical proofs, and executable verification live in [`sketches/frontier_tracks/track31_f4_res_xor_and_odd_sheet_covers/`](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/sketches/frontier_tracks/track31_f4_res_xor_and_odd_sheet_covers/):
- [`BRIEF.md`](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/sketches/frontier_tracks/track31_f4_res_xor_and_odd_sheet_covers/BRIEF.md) — Executive summary of Fronts A, B1, and B2, `[ADVANCE]` + `[WALL]` outcomes, and remaining open rims.
- [`PROOF_DRAFT.md`](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/sketches/frontier_tracks/track31_f4_res_xor_and_odd_sheet_covers/PROOF_DRAFT.md) — Complete human-readable mathematical proof architecture matching `Track31.lean` 1-to-1.
- [`verify_track31.py`](file:///home/futurepaul/dev/bitcoinmath-wt-track31/rhofloor/sketches/frontier_tracks/track31_f4_res_xor_and_odd_sheet_covers/verify_track31.py) — Standalone executable verifier passing `python3 -W error -B` with zero warnings.
