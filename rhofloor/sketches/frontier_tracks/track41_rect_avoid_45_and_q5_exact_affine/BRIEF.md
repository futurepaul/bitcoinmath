# Track 41 (`OPEN_PROBLEMS.md` #6 & #7):
# Universal Rectangular Codim-`(b - m + 3)` Surjectivity (`minAvoidCodim(4, b, K) = b`),
# Universal Odd-`b` `W*` 4-Case Parity Elimination & `𝔽₂` Symplectic Excess-Slice / `Q_5` Multiplicity Ceiling `≤ 17`,
# & Upgraded `𝔽₄`-Sound `Res(⊕)` Lower Bounds

## Executive Summary

Track 41 directly advances the two flagship Tier-2 open problems in `OPEN_PROBLEMS.md` (**#6** and **#7**), building on merged [`Track20.lean`](../../../RhoFloor/Frontier/Track20.lean), [`Track31.lean`](../../../RhoFloor/Frontier/Track31.lean), [`Track37Rect.lean`](../../../RhoFloor/Frontier/Track37Rect.lean), and [`Track37.lean`](../../../RhoFloor/Frontier/Track37.lean).

The Lean 4 formalization is split cleanly across **4 lightweight, zero-shard modules** under `rhofloor/RhoFloor/Frontier/` — every file strictly `< 4,500` lines, zero `sorry`/escape hatches, strict `autoImplicit false` / `relaxedAutoImplicit false`, and `100%` standard axioms `[propext, Classical.choice, Quot.sound]`:
- [`Track41RectCore.lean`](../../../RhoFloor/Frontier/Track41RectCore.lean) (`2,355` lines; `32` public theorems/lemmas, `3` public defs, `12` private helpers) — universal affine `GL_m` & full-row-rank hitting (`codim < b`), codim-2 `(P⁻¹, P)` surjectivity on `GL_m(K)` (`m ≥ 3`), and square codim-2 surjectivity unless `rank(T) = m - 1`.
- [`Track41Rect.lean`](../../../RhoFloor/Frontier/Track41Rect.lean) (`4,288` lines; `6` public theorems, `26` private helpers) — universal rectangular codim-`(b - m + 3)` surjectivity for ALL `4 ≤ m < b` over EVERY field `K`, closing `minAvoidCodim(4, b, K) = b` for ALL `b ≥ 5` (including `(4, 5) = 5`) and tightening `(5, 6)` and `(6, 7)` to `[5, 6]`.
- [`Track41Hyperbolic.lean`](../../../RhoFloor/Frontier/Track41Hyperbolic.lean) (`2,867` lines; `13` public theorems, `1` public def, `26` private helpers) — universal all-odd-`b` (`k ≥ 2`), all-`𝔽_q` `W*` 4-case parity elimination, universal `𝔽₂` symplectic excess-slice identity & saturated-direction total isotropy, and the `Q_5` `n = 19` affine multiplicity ceiling `≤ 17`.
- [`Track41.lean`](../../../RhoFloor/Frontier/Track41.lean) (`378` lines; `7` public theorems + re-exports all three submodules under `RhoFloor.Frontier.Track41`) — Front C non-vacuous `𝔽₄`-sound `Res(⊕)` lower-bound upgrades (`t`-block `Q_9` & `Q_11` seam covers, general `4 ≤ m < b` width/count/cover, exact `minAvoidCodim(4, b, F4) = b` / `(4, 5) = 5` with induced lower bounds, and upgraded `(5, 6)` / `(6, 7)` bounds).

---

### 1. Front A (`OPEN_PROBLEMS.md` #6) — Universal `minAvoidCodim(m, b, K) ≥ b - m + 4` (`4 ≤ m < b`) & Exact `minAvoidCodim(4, b, K) = b`

1. **Universal Rectangular Codim-`(b - m + 3)` Surjectivity (`[ADVANCE]` `matmul_surjective_of_codim_le_b_sub_m_add_3`):**
   - Over **EVERY** field `K` (finite or infinite, arbitrary characteristic, including `𝔽₂` and `𝔽₄`) and **ALL** `4 ≤ m < b`, **EVERY** affine sheet `z₀ + W ⊆ (K^{m × b})²` of codimension `≤ b - m + 3` (`finrank K W ≥ 2mb - (b - m + 3)`) maps **surjectively** onto `K^{m × m}` under `(X, Y) ↦ X * Yᵀ`.
   - This universally lifts Track 37's `b - m + 2` surjectivity threshold by `+1` across every `4 ≤ m < b`, proving `minAvoidCodim(m, b, K) ≥ b - m + 4` unconditionally.
   - Core proof architecture (`Track41RectCore.lean` + `Track41Rect.lean`):
     - **Affine `GL_m` & Full-Row-Rank Hitting (`glm_hits_codim_lt_m`, `full_row_rank_of_codim_lt_b`, `affine_sheet_full_row_rank_lt_b`):** Any affine sheet in `K^{m × b}` of codimension `< b` contains a full-row-rank matrix (and for `m = b`, hits `GL_m(K)`), over EVERY field `K`.
     - **Square Codim-2 Engine (`trace_inv_add_trace_codim2_surjective_glm`, `matmul_mm_codim2_surjective_of_isUnit`, `matmul_mm_codim2_surjective_unless_rank_m_sub_1`):** For **ALL `m ≥ 3`**, codimension-2 linear constraints on `(X, Y) ∈ (K^{m × m})²` hit EVERY target `T ∈ K^{m × m}` EXCEPT possibly `rank(T) = m - 1` (including every invertible `T` and every `rank(T) ≤ m - 2`).
     - **Rectangular Coupling & Rank-`(m - 1)` Recovery (`Track41Rect.lean`):** With `d = b - m ≥ 1` extra columns and `m ≥ 4`, first closing `rank(T) = m - 1` unconditionally via top-`r₀`/bottom-row reduction + Track 20 hitting subspaces (`H₁, H₂`), then closing left/right splits (`dim S_V ≤ d` or `dim S_U ≤ d`) via hitting-subspace quotient full-row-rank projection, and finally closing coupled cases (`dim S_U, dim S_V ≥ d + 1`) via 2-dim obstruction avoidance (`H₂`), finite-difference `d`-tuple perturbation (`alt_sum_det_shift_eq_zero`), residual independence, and pointwise rank-1 rigidity closes EVERY target `T` without any field-size or characteristic assumption.
2. **Complete Exact `m = 4` Infinite Family & Closed `(4, 5)` Flagship (`[ADVANCE]` `matmul_m4_rect_exact_min_avoid_codim`, `matmul_45_exact_min_avoid_codim`):**
   - Setting `m = 4` gives `b - 4 + 4 = b`, matching `Track20.matmul_rect_zero_row_avoiding_witness` (codim `b`) with **ZERO gap**:
     $$\mathrm{minAvoidCodim}(4, b, K) \;=\; b \qquad \text{for EVERY } b \ge 5 \text{ and EVERY field } K.$$
   - In particular, the flagship open bracket **`minAvoidCodim(4, 5, K) = 5`** in `OPEN_PROBLEMS.md` #6 is **100% closed** over every field `K`!
3. **Tightened Higher Brackets & Upgraded Sheet-Cover Floor (`[ADVANCE]` `matmul_56_min_avoid_codim_bracket_5_6`, `matmul_67_min_avoid_codim_bracket_5_6`, `matmul_rect_sheet_cover_lb_m4`):**
   - **`(5, 6)` narrowed `[4, 6] → [5, 6]`** over every field `K`.
   - **`(6, 7)` narrowed `[4, 6] → [5, 6]`** over every field `K` (against Track 20's upper-triangular `s(s + 1) = 6` witness).
   - Finite-field avoiding sheet covers of `(𝔽_q^{m × b})²` (`4 ≤ m < b`) now satisfy **`|I| ≥ q^{b - m + 4}`** (upgrading Track 37's `q^{b - m + 3}` by a full factor of `q`; yields lower bound `≥ q^b` at `m = 4`).
   - **Honest Open Rim:** Pinning down the exact break point `minAvoidCodim(m, m + 1, K) < m + 1` is now narrowed strictly to **`m ∈ {5, 6}`**: `(5, 6) ∈ [5, 6]` and `(6, 7) ∈ [5, 6]`.

---

### 2. Front B (`OPEN_PROBLEMS.md` #7) — Universal Odd-`b` `W*` 4-Case Parity Elimination, Universal `𝔽₂` Symplectic Excess-Slice & Isotropy, & `Q_5` `n = 19` Multiplicity Ceiling `≤ 17`

1. **Universal All-Odd-`b` (`k ≥ 2`), All-`𝔽_q` `W*` 4-Case Parity Elimination (`[ADVANCE]` `hyperbolic_odd_fq_wstar_universal_ineq`, `hyperbolic_odd_fq_affine_wstar_universal_ineq`):**
   - Generalizes Track 31/37's `Q_5`-only concentration-subspace extraction `W*` to **EVERY** odd dimension `b = 2k + 1` (`k ≥ 2`) and **EVERY** finite field `𝔽_q`:
     - Under the concentration trigger `2((c - 1)²(q^b - 1) + (c - 1)(q^{2k} - 1)) < M(M - 2)(q - 1)` (`c = M - q^{2k} ≥ 2`), `fq_odd_extract_wstar` extracts a `b`-dim totally singular subspace `W*` such that every `p ∈ W* \ {0}` has exact multiplicity `c` and every distinct pair `U₁ ≠ U₂ ∈ S` satisfies `U₁ ⊓ U₂ ≤ W*`.
     - Partitioning `S = F_k ⊔ F_{k-1}` by parity of `dim(U ⊓ W*)` (`≡ k (mod 2)` vs `≢ k (mod 2)`), same-parity pairs share `≥ q - 1` nonzero points inside `W*`, forcing every sheet in a family of size `> geomSum(q, r) · (c - 1) + 1` to satisfy `dim(U ⊓ W*) > r`.
     - A division-free 4-case arithmetic elimination over `(Fk.card, Fk1.card)` against `B_{k-2}, B_{k-1}, B_k` rules out `M` cleanly whenever the 5 certificate inequalities hold.
   - **Universal `𝔽₂` Linear Cover Upgrade (`[ADVANCE]` `ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2`):**
     - Proves unconditionally for **EVERY `k ≥ 2`** that every linear cover of `Q_{2k+1}⁻¹(0)` over `𝔽₂` satisfies
       $$\mathrm{cover}_{\mathrm{lin}}\bigl(Q_{2k+1}^{-1}(0), \mathbb{F}_2\bigr) \;\ge\; 2^{2k} + 2^{k-1} + 2,$$
       strictly improving Track 31's general `k ≥ 2` quadratic inequality (`hyperbolic_odd_fq_linear_cover_ineq`, which gives `2^{2k} + 2^{k-1} + 1`) for EVERY `k ≥ 2` — matching Track 31's already-exact `k = 2` linear result (`ip_f2_b5_linear_cover_exact_20`, `20 = 2^4 + 2^1 + 2`) from the unified `W*` proof and yielding strictly new linear lower bounds for every `k ≥ 3` (**`Q_7 ≥ 70`**, **`Q_9 ≥ 266`**, **`Q_11 ≥ 1042`** via `ip_f2_b7_linear_cover_ge_70`, `ip_f2_b9_linear_cover_ge_266`, `ip_f2_b11_linear_cover_ge_1042`).
   - **Four New Concrete All-Affine `𝔽_q` (`q ≥ 3`) Upgrades (`[ADVANCE]`):**
     - **`𝔽₂₃ Q_5` (`hyperbolic_b5_f23_cover_ge_280209`):** `≥ 280209` (up from Track 31's `280208`)
     - **`𝔽₅ Q_7` (`hyperbolic_b7_f5_cover_ge_15706`):** `≥ 15706` (up from Track 31's `15705`)
     - **`𝔽₄ Q_9` (`hyperbolic_b9_f4_cover_ge_65695`):** `≥ 65695` (up from Track 31's `65694`)
     - **`𝔽₄ Q_11` (`hyperbolic_b11_f4_cover_ge_1049205`):** `≥ 1049205` (up from Track 31's `1049204`)
2. **Universal `𝔽₂` All-Affine Symplectic Excess-Slice Identity & Saturated-Direction Total Isotropy (`[ADVANCE]` `f2_odd_cover_excess_slice_eq`, `f2_odd_cover_saturated_dirs_totally_isotropic`):**
   - For **ALL `b ≥ 1`** and ANY dim-`b` affine cover `(I, z, W)` of `Q_b⁻¹(0)` over `𝔽₂`, every nonzero direction `v ∈ 𝔽₂^{2b}` defines the slice `E_v = { y ∈ Q_b⁻¹(0) | B(v, y) = Q_b(v) + 1 }` of size `2^{2b - 2}`, satisfying the exact identity:
     $$2^{b - 1} + c(v) \;\le\; |I| \quad\text{and}\quad \sum_{y \in E_v} \bigl(m(y) - 1\bigr) \;=\; \bigl(|I| - 2^{b - 1} - c(v)\bigr) \cdot 2^{b - 1},$$
     where `c(v) = |{ α ∈ I | v ∈ W α }|`.
   - For **ALL `b ≥ 2, s ≥ 2`** and ANY dim-`b` affine cover of size `|I| = 2^{b - 1} + s` (note: `(b = 1, s = 1)` witnesses sharpness of the joint condition — `s = 1` fails at `b = 1`, where `C_1 = {(1, 0), (0, 1)}` has `B = 1` — whereas at `b = 1, s ≥ 2`, two distinct non-orthogonal saturated directions are already vacuously impossible since disjointness forces `2s ≤ 1 + s`), the saturated directions `C_s = { v ≠ 0 | c(v) = s }` span a **totally isotropic** subspace `V_s = span(C_s)` (`V_s ≤ hypPerp V_s`, hence `dim V_s ≤ b` and `|C_s| ≤ 2^b - 1`), and whenever `dim V_s = b`, EVERY overlap point `{ p | m(p) ≥ 2 }` lies inside a **single affine `b`-flat `p₀ + V_s`**!
3. **Eliminating `m(p₀) = 18` for Hypothetical 19-Sheet Affine `Q_5` Covers Over `𝔽₂` (`[ADVANCE]` `ip_f2_b5_affine19_mult_le_17`):**
   - Proves unconditionally that in ANY 19-sheet affine cover `(I, z, W)` of `Q_5⁻¹(0)` over `𝔽₂`, **NO point can have multiplicity `≥ 18`**: every `p ∈ Q_5⁻¹(0)` satisfies `m(p) ≤ 17`.
   - Combined with Track 37's `ip_f2_b5_affine19_mult_window` (`≥ 6` on dim-5 sheets, to which every cover extends via `Track37.hyperbolic_f2_affine_sheet_extends_to_dim_b`), this strictly narrows the hypothetical 19-sheet affine multiplicity window from **`[6, 18]` to `[6, 17]`**.
   - **Honest Open Rim:** Settling whether a genuinely non-linear 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂` exists (`[19, 20]`, full 10-bit cube `[50, 51]`, now localized on dim-5 covers to `6 ≤ max_p m(p) ≤ 17`), closing `𝔽₃ Q_5 ∈ [88, 91]` / `𝔽₄ Q_5 ∈ [268, 274]` / `𝔽₅ Q_5 ∈ [643, 653]`, and sharpening the all-affine `𝔽₂` odd-`b` asymptotic exponent `2^{2k/3} → 2^k` remain open.

---

### 3. Front C — Upgraded Non-Vacuous `𝔽₄`-Sound `Res(⊕)` Lower Bounds

1. **`[ADVANCE]` `res_xor_f4_tblock_q9_seam_cover_ge_65695` & `res_xor_f4_tblock_q11_seam_cover_ge_1049205`:**
   - Under **variety projection surjectivity** (`π(variety_{𝔽₄}(F)) ⊇ (Q_b⁻¹(0))^t`) and **first-capture confinement** (every first-capture seam step `u` of `pf` has `sheet_{𝔽₄}(pf.lines[u])` mapped by `π` into `(Q_b⁻¹(0))^t`), upgrades Track 31's exponential `t`-block `Q_9` first-capture seam cover to **`≥ 65695 · 65537^{t - 1}`** (was `65694 · 65537^{t - 1}`) and `t`-block `Q_11` to **`≥ 1049205 · 1048577^{t - 1}`** (was `1049204 · 1048577^{t - 1}`). Note that without first-capture confinement an unconfined refutation can have only one first-capture step; each theorem is paired directly with `Track31.exists_satisfiable_confined_tblock_seam_refutation` (`b = 9, n = 36t + 1` and `b = 11, n = 44t + 1`) certifying 100% kernel non-vacuity of all hypotheses (including Boolean unsatisfiability, variety projection surjectivity, and first-capture confinement).
2. **`[ADVANCE]` `res_xor_f4_rect_matmul_m4_upgraded_width_and_count`:**
   - Upgrades Track 37's unconditional rectangular `𝔽₄`-sound `Res(⊕)` lower bounds by `+1` codimension across ALL `4 ≤ m < b`:
     - Every `𝔽₄`-sound input clause `C` with `(sheet F4 C).Nonempty` has codimension & literal width **`≥ b - m + 4`**;
     - Every `GhostRefutation` has **`≥ 2^{b - m + 4}`** input-clause line indices (from avoiding codimension alone);
     - Every `𝔽₄`-domain cover avoiding clause-dependent targets has **`≥ 4^{b - m + 4}`** sheets.
3. **`[ADVANCE]` `res_xor_f4_matmul_m4_exact_threshold`, `res_xor_f4_matmul_45_exact_lb`, `res_xor_f4_matmul_56_upgraded_lb`, `res_xor_f4_matmul_67_upgraded_lb`:**
   - Exact `minAvoidCodim(4, b, F4) = b` (`b ≥ 5`) paired with its induced lower bounds (width `≥ b`, Boolean input lines `≥ 2^b`, `𝔽₄`-domain cover `≥ 4^b`);
   - Concrete `(4, 5)` induced lower bounds **`5 / 32 / 1024`** from the exact codimension threshold `minAvoidCodim(4, 5, F4) = 5` (upgrading Track 37's `4 / 16 / 256`);
   - Concrete `(5, 6)` and `(6, 7)` upgraded lower bounds **`5 / 32 / 1024`** (was `4 / 16 / 256`).
   *(Induced lower bounds only — `5 / 32 / 1024` are NOT claimed to be exact cover/refutation sizes; e.g., `Track31.lean:4569–4575` already yields `≥ 50` on the 10-bit cube, and no matching upper-bound sheet covers or `Res(⊕)` refutations are claimed in Track 41.)*

---

### Comparison Summary: Tracks 20 / 31 / 37 vs. Track 41

| Target | Pre-Track 41 Best (Track 20 / 31 / 37) | Track 41 Result | Status |
|---|---|---|---|
| `minAvoidCodim(m, b, K)` (`4 ≤ m < b`, all `K`) | `≥ b - m + 3` (Track 37) | **`≥ b - m + 4`** (`Track41Rect`) | **+1 universal lift** |
| `minAvoidCodim(4, b, K)` (`b ≥ 5`, all `K`) | `∈ [b - 1, b]` (Track 37) | **`= b` exact** (`Track41Rect`) | **INFINITE FAMILY CLOSED** |
| `minAvoidCodim(4, 5, K)` (all `K`, Open #6 flagship) | `∈ [4, 5]` (Track 37) | **`= 5` exact** (`Track41Rect`) | **100% CLOSED** |
| `minAvoidCodim(5, 6, K)` (all `K`) | `∈ [4, 6]` (Track 37) | **`∈ [5, 6]`** (`Track41Rect`) | Tightened |
| `minAvoidCodim(6, 7, K)` (all `K`) | `∈ [4, 6]` (Track 37) | **`∈ [5, 6]`** (`Track41Rect`) | Tightened |
| Rect avoiding cover `|I|` (`4 ≤ m < b`, `𝔽_q`) | `≥ q^{b - m + 3}` (Track 37) | **`≥ q^{b - m + 4}`** (`Track41Rect`) | **×`q` upgrade** |
| `cover_lin(Q_{2k+1}⁻¹(0), 𝔽₂)` (`k ≥ 2`) | `≥ 2^{2k} + 2^{k-1} + 1` general ineq (`Track31`); `= 20` exact at `k = 2` | **`≥ 2^{2k} + 2^{k-1} + 2`** (`Track41Hyperbolic`) | **+1 over general ineq** (matches `k=2` exact `20`; new `Q_7≥70`, `Q_9≥266`, `Q_11≥1042`) |
| `cover_aff(Q_5⁻¹(0), 𝔽₂₃)` | `≥ 280208` (Track 31) | **`≥ 280209`** (`Track41Hyperbolic`) | +1 upgrade |
| `cover_aff(Q_7⁻¹(0), 𝔽₅)` | `≥ 15705` (Track 31) | **`≥ 15706`** (`Track41Hyperbolic`) | +1 upgrade |
| `cover_aff(Q_9⁻¹(0), 𝔽₄)` & `t`-block `Res(⊕)` | `≥ 65694` / `65694 · 65537^{t-1}` (Track 31) | **`≥ 65695` / `65695 · 65537^{t-1}`** | +1 + non-vacuous `Res(⊕)` |
| `cover_aff(Q_11⁻¹(0), 𝔽₄)` & `t`-block `Res(⊕)` | `≥ 1049204` / `1049204 · 1048577^{t-1}` (Track 31) | **`≥ 1049205` / `1049205 · 1048577^{t-1}`** | +1 + non-vacuous `Res(⊕)` |
| `Q_5⁻¹(0)` over `𝔽₂` `n = 19` mult window | `max_p m(p) ∈ [6, 18]` (Track 37) | **`max_p m(p) ∈ [6, 17]`** (`Track41Hyperbolic`) | `m = 18` eliminated; `[19, 20]` still open |
| `(4, 5)` `𝔽₄`-sound `Res(⊕)` width / lines / cover | `4 / 16 / 256` (Track 37) | **`5 / 32 / 1024`** (`Track41`) | Induced by exact codim `5` (lower bounds only) |

---

## Verification Artifacts
- Lean 4 formalizations:
  - [`RhoFloor/Frontier/Track41RectCore.lean`](../../../RhoFloor/Frontier/Track41RectCore.lean)
  - [`RhoFloor/Frontier/Track41Rect.lean`](../../../RhoFloor/Frontier/Track41Rect.lean)
  - [`RhoFloor/Frontier/Track41Hyperbolic.lean`](../../../RhoFloor/Frontier/Track41Hyperbolic.lean)
  - [`RhoFloor/Frontier/Track41.lean`](../../../RhoFloor/Frontier/Track41.lean)
- Lean status, declaration inventory, & verbatim `#print axioms` audit: [`RhoFloor/Frontier/TRACK41_LEAN_STATUS.md`](../../../RhoFloor/Frontier/TRACK41_LEAN_STATUS.md)
- Complete mathematical proof draft: [`PROOF_DRAFT.md`](./PROOF_DRAFT.md)
- Independent executable verifier (`taskset -c 5 python3 -W error -B`): [`verify_track41.py`](./verify_track41.py)
