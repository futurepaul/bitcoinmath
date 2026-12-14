# Track 41 Lean 4 Formalization Status (`OPEN_PROBLEMS.md` #6 & #7: Universal `minAvoidCodim(4, b, K) = b` & `b - m + 4` Floor, Universal Odd-`b` `W*` 4-Case Elimination, Universal `𝔽₂` Symplectic Excess-Slice & Isotropy (`Q_5` `n = 19` Ceiling `≤ 17`), & Upgraded `𝔽₄`-Sound `Res(⊕)`)

**Formalization modules (clean 4-file split, EVERY file strictly `< 4,500` lines, single unified namespace `RhoFloor.Frontier.Track41`):**
- [`Track41RectCore.lean`](./Track41RectCore.lean) (`2,355` lines `< 4,500`; `32` public theorems/lemmas, `3` public defs, `12` private helpers) — Section 1.1–1.2 (Front A core: universal affine `GL_m` & full-row-rank hitting `codim < b`, codim-2 `(P⁻¹, P)` surjectivity on `GL_m(K)` for `m ≥ 3`, and square codim-2 surjectivity unless `rank(T) = m - 1`).
- [`Track41Rect.lean`](./Track41Rect.lean) (`4,288` lines `< 4,500`; `6` public theorems, `26` private helpers) — Section 1.3–1.4 (Front A headline: universal rectangular codim-`(b - m + 3)` surjectivity for ALL `4 ≤ m < b` over EVERY field `K`, exact `minAvoidCodim(4, b, K) = b` for ALL `b ≥ 5` incl. `(4, 5) = 5`, tightened `(5, 6)` & `(6, 7)` brackets `[5, 6]`, and `|K|^{b - m + 4}` finite-field cover lower bound).
- [`Track41Hyperbolic.lean`](./Track41Hyperbolic.lean) (`2,867` lines `< 4,500`; `13` public theorems, `1` public def, `26` private helpers) — Section 2 (Front B: universal all-odd-`b` (`k ≥ 2`), all-`𝔽_q` `W*` 4-case parity elimination, universal `𝔽₂` linear upgrade `2^{2k} + 2^{k-1} + 2`, four concrete `𝔽_q` all-affine upgrades, universal `𝔽₂` symplectic excess-slice identity & saturated-direction total isotropy, and `Q_5` `n = 19` multiplicity ceiling `≤ 17`).
- [`Track41.lean`](./Track41.lean) (`378` lines `< 4,500`; `7` public theorems + public re-export of `Track41RectCore`, `Track41Rect`, and `Track41Hyperbolic`) — Section 3 (Front C: upgraded non-vacuous `𝔽₄`-sound `Res(⊕)` `t`-block `Q_9` / `Q_11` seam covers & rectangular width/count/cover lower bounds).
- **Combined public API:** **`58` public theorems/lemmas** (`38` Front A + `13` Front B + `7` Front C) + `4` public defs, `0` custom `axiom`s, `9,888` total lines across 4 files (all strictly `< 4,500`).

**Verification commands & results (Core 5, `MemoryMax=8G`, `MemorySwapMax=0`, `LEAN_NUM_THREADS=1`):**
```bash
cd rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 \
  env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track41RectCore.lean
# Exit code: 0 (12s) — ZERO errors, ZERO warnings.

cd rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 \
  env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track41Rect.lean
# Exit code: 0 (41s) — ZERO errors, ZERO warnings.

cd rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 \
  env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track41Hyperbolic.lean
# Exit code: 0 (36s) — ZERO errors, ZERO warnings.

cd rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 \
  env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track41.lean
# Exit code: 0 (4s) — ZERO errors, ZERO warnings.

cd rhofloor && \
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 \
  env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track41
# Exit code: 0 — Build completed successfully (6385 jobs), ZERO errors, ZERO warnings.
```

**Integrity & Import Audit:**
- **Zero-Shard / Lightweight Import Rule:**
  - `Track41RectCore.lean`: ONLY `Track20`, `Track31`, `Track37Rect`.
  - `Track41Rect.lean`: ONLY `Track20`, `Track31`, `Track37Rect`, `Track41RectCore`.
  - `Track41Hyperbolic.lean`: ONLY `Track20`, `Track31`, `Track37`.
  - `Track41.lean`: ONLY `Track20`, `Track31`, `Track37Rect`, `Track37`, `Track41RectCore`, `Track41Rect`, `Track41Hyperbolic`.
  - Zero Era-1/2 shards, zero omnibus `Mathlib` import.
- **Forbidden Tokens (raw case-insensitive substring scan across ALL 4 `.lean` files including comments):**
  - `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `implemented_by` / `extern` / `maxRecDepth` / `maxHeartbeats` / `linter.`: **0 matches** across all `9,888` lines.
- **`set_option`:** ONLY `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` in every file; zero linter suppressions, zero heartbeat/recursion overrides.
- **Axiom Audit:** All **`58/58`** public theorems and lemmas across all 4 files were audited via `#print axioms` through guarded `lake env lean --stdin` on Core 5; **100%** depend strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Master Inventory of Public Declarations (`58` Theorems/Lemmas + `4` Defs)

### Section 1A — `[FRONT A CORE]` Universal `GL_m`, Full-Row-Rank, & Square Codim-2 Primitives ([`Track41RectCore.lean`](./Track41RectCore.lean): `32` Public Theorems/Lemmas, `3` Defs)

| Kind | Lean Name | Line | Summary |
|---|---|---|---|
| `lemma` | `matDot_zero_left` | [L36](./Track41RectCore.lean#L36) | `matDot 0 B = 0` |
| `lemma` | `matDot_single_right` | [L40](./Track41RectCore.lean#L40) | `matDot A (Matrix.single r s v) = A r s * v` |
| `lemma` | `matDot_mul_right` | [L51](./Track41RectCore.lean#L51) | `matDot A (B * C) = matDot (A * Cᵀ) B` |
| `lemma` | `matDot_mul_left` | [L59](./Track41RectCore.lean#L59) | `matDot A (B * C) = matDot (Bᵀ * A) C` |
| `lemma` | `matDot_transpose` | [L72](./Track41RectCore.lean#L72) | `matDot Aᵀ Bᵀ = matDot A B` |
| `lemma` | `matDot_add_left` | [L77](./Track41RectCore.lean#L77) | Left additivity of `matDot` |
| `lemma` | `matDot_smul_left` | [L82](./Track41RectCore.lean#L82) | Left scalar homogeneity of `matDot` |
| `lemma` | `matDot_sum_left` | [L87](./Track41RectCore.lean#L87) | Finite-sum linearity of `matDot` |
| `def` | `evalMatRight` | [L112](./Track41RectCore.lean#L112) | Right multiplication linear map `A ↦ A.mulVec n` |
| `def` | `evalOnTuple` | [L118](./Track41RectCore.lean#L118) | Column-tuple evaluation map on `d`-tuples `n : Fin d → (Fin b → K)` |
| `def` | `dotLin` | [L124](./Track41RectCore.lean#L124) | Row-dot linear map from `k`-tuples of vectors |
| `lemma` | `dotLin_ker_finrank_ge` | [L130](./Track41RectCore.lean#L130) | `b - k ≤ finrank (ker (dotLin v))` |
| `lemma` | `li_singleton` | [L138](./Track41RectCore.lean#L138) | Single nonzero vector is linearly independent |
| `lemma` | `li_two_of_not_smul` | [L144](./Track41RectCore.lean#L144) | Two non-collinear vectors are linearly independent |
| `lemma` | `li_snoc_of_not_mem_span` | [L157](./Track41RectCore.lean#L157) | Appending a vector outside span preserves linear independence |
| `lemma` | `dot_surj_of_li` | [L173](./Track41RectCore.lean#L173) | Linearly independent vectors yield surjective dot-evaluation |
| `lemma` | `exists_unit_first_rows` | [L210](./Track41RectCore.lean#L210) | Extends `k` linearly independent rows to `P ∈ GL_b(K)` |
| `lemma` | `exists_unit_row0` | [L258](./Track41RectCore.lean#L258) | Extends a single nonzero row to `P ∈ GL_b(K)` |
| `lemma` | `exists_unit_mapping_li` | [L264](./Track41RectCore.lean#L264) | Maps a linearly independent tuple to standard basis via `GL_b(K)` |
| `lemma` | `exists_row_reduction_split` | [L292](./Track41RectCore.lean#L292) | Row-reduces a family of linear maps into rank-`r` full-rank prefix + zero suffix |
| `lemma` | `li_of_unit_row_transform` | [L399](./Track41RectCore.lean#L399) | Invertible row mixing preserves linear independence |
| `lemma` | `eq_of_unit_row_transform_eq` | [L418](./Track41RectCore.lean#L418) | Invertible row mixing preserves linear constraint satisfaction |
| `lemma` | `not_mem_two_proper_subspaces` | [L428](./Track41RectCore.lean#L428) | Vector-space union avoidance helper |
| `theorem` | `glm_hits_codim_lt_m` | [L486](./Track41RectCore.lean#L486) | **`[ADVANCE]`** Every affine subspace of `K^{m×m}` of codim `< m` hits `GL_m(K)` (every field `K`) |
| `theorem` | `full_row_rank_of_codim_lt_b` | [L755](./Track41RectCore.lean#L755) | **`[ADVANCE]`** Every codim-`< b` constraint system in `K^{m×b}` hits a full-row-rank matrix |
| `lemma` | `affine_sheet_full_row_rank_lt_b` | [L888](./Track41RectCore.lean#L888) | Submodule-form wrapper for `full_row_rank_of_codim_lt_b` |
| `lemma` | `finrank_span_singleton_le1` | [L1008](./Track41RectCore.lean#L1008) | `finrank (span {v}) ≤ 1` |
| `lemma` | `exists_mulVec_ne_zero` | [L1182](./Track41RectCore.lean#L1182) | Nonzero matrix has a nonzero matrix-vector product |
| `lemma` | `rank_one_rigidity_pair` | [L1236](./Track41RectCore.lean#L1236) | Pointwise rank-1 rigidity: LI `A₀, A₁` with `{A₀ u, A₁ u}` LD for all `u` factor as `A_r = a w_rᵀ` (`a ≠ 0`, `w₀, w₁` LI) |
| `theorem` | `trace_inv_add_trace_codim2_surjective_glm` | [L1515](./Track41RectCore.lean#L1515) | **`[ADVANCE]`** Codim-2 `(P, P⁻¹)` Frobenius surjectivity on `GL_m(K)` for ALL `m ≥ 3` and EVERY field `K` |
| `lemma` | `matmul_mm_codim1_surjective` | [L1811](./Track41RectCore.lean#L1811) | Square codim-1 surjectivity (`m ≥ 3`, every field `K`) |
| `theorem` | `matmul_mm_codim2_surjective_of_isUnit` | [L1836](./Track41RectCore.lean#L1836) | **`[ADVANCE]`** Square codim-2 surjectivity onto EVERY invertible target `T ∈ GL_m(K)` (`m ≥ 3`) |
| `lemma` | `exists_diag_normal_form` | [L1876](./Track41RectCore.lean#L1876) | Gaussian equivalence `T = U · diag(I_r, 0) · Vᵀ` |
| `lemma` | `exists_dual_orth_block` | [L1993](./Track41RectCore.lean#L1993) | Dual orthogonal nullspace block solver (`m - r ≥ 2`) |
| `lemma` | `matmul_mm_codim2_surjective_unless_rank_m_sub_1` | [L2057](./Track41RectCore.lean#L2057) | **`[ADVANCE]`** Square codim-2 surjectivity (**`m ≥ 3`**) onto EVERY target with `rank(T) ≠ m - 1` |

---

### Section 1B — `[FRONT A HEADLINE / OPEN PROBLEM #6]` Universal Rectangular Codim-`(b - m + 3)` Surjectivity & Exact `minAvoidCodim(4, b, K) = b` ([`Track41Rect.lean`](./Track41Rect.lean): `6` Public Theorems)

| Tag | Lean Theorem Name | Line | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `matmul_surjective_of_codim_le_b_sub_m_add_3` | [L3927](./Track41Rect.lean#L3927) | **Universal Rectangular Codim-`(b - m + 3)` Surjectivity (`4 ≤ m < b`, Every Field `K`):** Every affine sheet `z₀ + W ⊆ (K^{m×b})²` of codim `≤ b - m + 3` surjects onto `K^{m×m}` under `X * Yᵀ`. |
| `[ADVANCE]` | `matmul_m4_rect_exact_min_avoid_codim` | [L4174](./Track41Rect.lean#L4174) | **Complete Exact `m = 4` Family (`b ≥ 5`, Every Field `K`):** `minAvoidCodim(4, b, K) = b` exact (matching `Track20.matmul_rect_zero_row_avoiding_witness`). |
| `[ADVANCE]` | `matmul_45_exact_min_avoid_codim` | [L4189](./Track41Rect.lean#L4189) | **Closes Open Problem #6 Flagship `(4, 5)`:** `minAvoidCodim(4, 5, K) = 5` exact over EVERY field `K`. |
| `[ADVANCE]` | `matmul_56_min_avoid_codim_bracket_5_6` | [L4202](./Track41Rect.lean#L4202) | **Tightens `(5, 6)` `[4, 6] → [5, 6]`** over every field `K`. |
| `[ADVANCE]` | `matmul_67_min_avoid_codim_bracket_5_6` | [L4216](./Track41Rect.lean#L4216) | **Tightens `(6, 7)` `[4, 6] → [5, 6]`** over every field `K` (against Track 20's `s(s+1) = 6` witness). |
| `[ADVANCE]` | `matmul_rect_sheet_cover_lb_m4` | [L4232](./Track41Rect.lean#L4232) | **Upgraded Finite-Field Avoiding Cover Lower Bound (`4 ≤ m < b`):** `|K|^{b - m + 4} ≤ I.card` (×`|K|` over Track 37). |

---

### Section 2 — `[FRONT B / OPEN PROBLEM #7]` Universal Odd-`b` `W*` 4-Case Elimination, Universal `𝔽₂` Symplectic Engine, & `Q_5` `n = 19` Multiplicity Ceiling `≤ 17` ([`Track41Hyperbolic.lean`](./Track41Hyperbolic.lean): `13` Public Theorems, `1` Def)

| Tag | Lean Name | Line | What It Proves |
|---|---|---|---|
| `[INFRA]` | `def geomSum` | [L335](./Track41Hyperbolic.lean#L335) | Division-free geometric sum `∑_{i < r} q^i` |
| `[ADVANCE]` | `hyperbolic_odd_fq_wstar_universal_ineq` | [L633](./Track41Hyperbolic.lean#L633) | **Universal All-Odd-`b` (`k ≥ 2`), All-`𝔽_q` Linear `W*` 4-Case Parity Elimination:** rules out any deduplicated maximal linear cover satisfying the 5 division-free `W*` certificate inequalities. |
| `[ADVANCE]` | `hyperbolic_odd_fq_affine_wstar_universal_ineq` | [L837](./Track41Hyperbolic.lean#L837) | **All-Affine `𝔽_q` (`q ≥ 3`) Wrapper** for `hyperbolic_odd_fq_wstar_universal_ineq`. |
| `[ADVANCE]` | `ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2` | [L957](./Track41Hyperbolic.lean#L957) | **Universal `𝔽₂` Odd-`b` Linear Upgrade (`k ≥ 2`):** `2^{2k} + 2^{k-1} + 2 ≤ I.card` (beats Track 31's general `k ≥ 2` inequality for all `k ≥ 2`; matches Track 31's already-exact `k = 2` value `20`; new records for all `k ≥ 3`). |
| `[ADVANCE]` | `ip_f2_b7_linear_cover_ge_70` | [L1042](./Track41Hyperbolic.lean#L1042) | Concrete `𝔽₂` linear upgrade at `Q_7⁻¹(0)`: `≥ 70` (was `69`). |
| `[ADVANCE]` | `ip_f2_b9_linear_cover_ge_266` | [L1050](./Track41Hyperbolic.lean#L1050) | Concrete `𝔽₂` linear upgrade at `Q_9⁻¹(0)`: `≥ 266` (was `265`). |
| `[ADVANCE]` | `ip_f2_b11_linear_cover_ge_1042` | [L1058](./Track41Hyperbolic.lean#L1058) | Concrete `𝔽₂` linear upgrade at `Q_11⁻¹(0)`: `≥ 1042` (was `1041`). |
| `[ADVANCE]` | `hyperbolic_b5_f23_cover_ge_280209` | [L1106](./Track41Hyperbolic.lean#L1106) | Concrete all-affine `𝔽₂₃` `Q_5` upgrade: `≥ 280209` (was `280208`). |
| `[ADVANCE]` | `hyperbolic_b7_f5_cover_ge_15706` | [L1124](./Track41Hyperbolic.lean#L1124) | Concrete all-affine `𝔽₅` `Q_7` upgrade: `≥ 15706` (was `15705`). |
| `[ADVANCE]` | `hyperbolic_b9_f4_cover_ge_65695` | [L1143](./Track41Hyperbolic.lean#L1143) | Concrete all-affine `𝔽₄` `Q_9` upgrade: `≥ 65695` (was `65694`). |
| `[ADVANCE]` | `hyperbolic_b11_f4_cover_ge_1049205` | [L1160](./Track41Hyperbolic.lean#L1160) | Concrete all-affine `𝔽₄` `Q_11` upgrade: `≥ 1049205` (was `1049204`). |
| `[ADVANCE]` | `f2_odd_cover_excess_slice_eq` | [L1308](./Track41Hyperbolic.lean#L1308) | **Universal `𝔽₂` Symplectic Excess-Slice Identity (All `b ≥ 1`):** `2^{b-1} + c(v) ≤ |I|` and `∑_{y ∈ E_v} (m(y) - 1) = (|I| - 2^{b-1} - c(v)) · 2^{b-1}`. |
| `[ADVANCE]` | `f2_odd_cover_saturated_dirs_totally_isotropic` | [L1550](./Track41Hyperbolic.lean#L1550) | **Universal `𝔽₂` Saturated-Direction Total Isotropy (All `b ≥ 2, s ≥ 2`):** `V_s = span(C_s)` is totally isotropic (`dim ≤ b`, `|C_s| ≤ 2^b - 1`), and when `dim V_s = b`, all overlap points `{p | m(p) ≥ 2}` lie in a single affine `b`-flat `p₀ + V_s`. |
| `[ADVANCE]` | `ip_f2_b5_affine19_mult_le_17` | [L2133](./Track41Hyperbolic.lean#L2133) | **Eliminates `m(p₀) ≥ 18` for 19-Sheet Affine `Q_5` Covers Over `𝔽₂`:** strictly narrows the hypothetical multiplicity window from `[6, 18]` to `[6, 17]`. |

---

### Section 3 — `[FRONT C]` Upgraded Non-Vacuous `𝔽₄`-Sound `Res(⊕)` Lower Bounds ([`Track41.lean`](./Track41.lean): `7` Public Theorems + Full Re-Export)

| Tag | Lean Theorem Name | Line | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `res_xor_f4_tblock_q9_seam_cover_ge_65695` | [L82](./Track41.lean#L82) | Under variety projection surjectivity & first-capture confinement, `t`-block `Q_9` `𝔽₄`-sound `Res(⊕)` seam cover **`≥ 65695 · 65537^{t-1}`** + kernel non-vacuity witness (`n = 36t + 1`). |
| `[ADVANCE]` | `res_xor_f4_tblock_q11_seam_cover_ge_1049205` | [L137](./Track41.lean#L137) | Under variety projection surjectivity & first-capture confinement, `t`-block `Q_11` `𝔽₄`-sound `Res(⊕)` seam cover **`≥ 1049205 · 1048577^{t-1}`** + kernel non-vacuity witness (`n = 44t + 1`). |
| `[ADVANCE]` | `res_xor_f4_rect_matmul_m4_upgraded_width_and_count` | [L195](./Track41.lean#L195) | General `4 ≤ m < b` `𝔽₄`-sound `Res(⊕)` lower bounds: width & codim `≥ b - m + 4`, Boolean input lines `≥ 2^{b-m+4}`, `𝔽₄` avoiding cover `≥ 4^{b-m+4}`. |
| `[ADVANCE]` | `res_xor_f4_matmul_m4_exact_threshold` | [L303](./Track41.lean#L303) | Exact `minAvoidCodim(4, b, F4) = b` (`b ≥ 5`) witness paired with induced `b / 2^b / 4^b` lower bounds (lower bounds only). |
| `[ADVANCE]` | `res_xor_f4_matmul_45_exact_lb` | [L328](./Track41.lean#L328) | Concrete `(4, 5)` induced lower bounds **`5 / 32 / 1024`** from exact `minAvoidCodim(4, 5, F4) = 5` (upgrading Track 37's `4 / 16 / 256`; lower bounds only). |
| `[ADVANCE]` | `res_xor_f4_matmul_56_upgraded_lb` | [L345](./Track41.lean#L345) | Concrete `(5, 6)` upgraded lower bounds **`5 / 32 / 1024`** (was `4 / 16 / 256`). |
| `[ADVANCE]` | `res_xor_f4_matmul_67_upgraded_lb` | [L362](./Track41.lean#L362) | Concrete `(6, 7)` upgraded lower bounds **`5 / 32 / 1024`** (was `4 / 16 / 256`). |

---

## 2. Verbatim `#print axioms` Verification Output (`58/58` Public Theorems & Lemmas)

Verified directly against compiled [`Track41.lean`](./Track41.lean) (re-exporting [`Track41RectCore.lean`](./Track41RectCore.lean), [`Track41Rect.lean`](./Track41Rect.lean), and [`Track41Hyperbolic.lean`](./Track41Hyperbolic.lean)) via guarded `lake env lean --stdin` on Core 5 (`MemoryMax=8G`, exit code `0`):

```text
'RhoFloor.Frontier.Track41.matDot_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matDot_single_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matDot_mul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matDot_mul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matDot_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matDot_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matDot_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matDot_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.dotLin_ker_finrank_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.li_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.li_two_of_not_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.li_snoc_of_not_mem_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.dot_surj_of_li' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.exists_unit_first_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.exists_unit_row0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.exists_unit_mapping_li' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.exists_row_reduction_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.li_of_unit_row_transform' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.eq_of_unit_row_transform_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.not_mem_two_proper_subspaces' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.glm_hits_codim_lt_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.full_row_rank_of_codim_lt_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.affine_sheet_full_row_rank_lt_b' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.finrank_span_singleton_le1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.exists_mulVec_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.rank_one_rigidity_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.trace_inv_add_trace_codim2_surjective_glm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.matmul_mm_codim1_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matmul_mm_codim2_surjective_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.exists_diag_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.exists_dual_orth_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matmul_mm_codim2_surjective_unless_rank_m_sub_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.matmul_surjective_of_codim_le_b_sub_m_add_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.matmul_m4_rect_exact_min_avoid_codim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.matmul_45_exact_min_avoid_codim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.matmul_56_min_avoid_codim_bracket_5_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.matmul_67_min_avoid_codim_bracket_5_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.matmul_rect_sheet_cover_lb_m4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.hyperbolic_odd_fq_wstar_universal_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.hyperbolic_odd_fq_affine_wstar_universal_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.ip_f2_odd_linear_cover_ge_2pow2k_add_half_add_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.ip_f2_b7_linear_cover_ge_70' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.ip_f2_b9_linear_cover_ge_266' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.ip_f2_b11_linear_cover_ge_1042' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.hyperbolic_b5_f23_cover_ge_280209' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.hyperbolic_b7_f5_cover_ge_15706' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.hyperbolic_b9_f4_cover_ge_65695' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.hyperbolic_b11_f4_cover_ge_1049205' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.f2_odd_cover_excess_slice_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.f2_odd_cover_saturated_dirs_totally_isotropic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.ip_f2_b5_affine19_mult_le_17' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.res_xor_f4_tblock_q9_seam_cover_ge_65695' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.res_xor_f4_tblock_q11_seam_cover_ge_1049205' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.res_xor_f4_rect_matmul_m4_upgraded_width_and_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.res_xor_f4_matmul_m4_exact_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track41.res_xor_f4_matmul_45_exact_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.res_xor_f4_matmul_56_upgraded_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track41.res_xor_f4_matmul_67_upgraded_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 3. Verbatim Independent Python Verifier Transcript

Command:
```bash
taskset -c 5 python3 -W error -B \
  rhofloor/sketches/frontier_tracks/track41_rect_avoid_45_and_q5_exact_affine/verify_track41.py
```

Output (exit code `0`):
```text
  [OK] Track41RectCore.lean: 2355 lines (< 4500), 32 public thm/lem, 3 public def, 0 forbidden tokens
  [OK] Track41Rect.lean: 4288 lines (< 4500), 6 public thm/lem, 0 public def, 0 forbidden tokens
  [OK] Track41Hyperbolic.lean: 2867 lines (< 4500), 13 public thm/lem, 1 public def, 0 forbidden tokens
  [OK] Track41.lean: 378 lines (< 4500), 7 public thm/lem, 0 public def, 0 forbidden tokens
[PASS] Lean hygiene audit: 4 files (9888 lines), 58 public thm/lem, zero Era-2 shards.
[PASS] Zero forbidden file-URI strings across all 8 Track 41 deliverables.
[PASS] Front A GL_3(F2) codim-2 (P, P^-1) surjectivity verified across 83 cases (|GL_3(F2)|=168).
[PASS] Front A (4,5) codim-4 surjectivity (rank-3 & rank-4 targets), (4,5) codim-5 witness, & (6,7) codim-6 witness (omits diag(I_4,0_2), hits I_6) verified.
[PASS] Front B universal W* 4-case elimination verified (F2 k=2..15 + F23 Q5, F5 Q7, F4 Q9, F4 Q11).
[PASS] Front B F2 symplectic engine verified: all 60 (b=2) & 1008 (b=3) polar-one pairs, b=2 & b=3 (s=2) covers, (b=1,s=1) joint sharpness, & Q5 m<=17 arithmetic proof checks.
[PASS] Front C F4 Res(xor) seam & rectangular constants verified.
ALL TRACK 41 CHECKS PASSED.
```
