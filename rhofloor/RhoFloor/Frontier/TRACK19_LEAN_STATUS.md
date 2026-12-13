# Track 19 Lean 4 Formalization Status (Exact Pointwise-Sharp Polarized `MM_n` Extraction `c*(n, h, K) = n - ⌊√h⌋` Over Every Field `K`)

**Formalization file:** [`RhoFloor/Frontier/Track19.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean) (`3,604` lines, `83` proved declarations: `21` public `theorem`s, `62` public `lemma`s)

**Verification command & result:**
```bash
cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track19.lean
# Exit code: 0 (ZERO errors, ZERO warnings, ZERO output)
```

**Integrity audit:**
- Imports: 100% self-contained, importing **only Mathlib4** (`Mathlib.Algebra.Field.ZMod`, `Mathlib.Algebra.Polynomial.Roots`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.LinearAlgebra.Matrix.DotProduct`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.Data.Fintype.Card`, `Mathlib.Tactic`).
- `sorry`: **0** (only mentioned in header docstring)
- Custom `axiom`: **0**
- `native_decide`: **0**
- `unsafe` / `admit` / `implemented_by` / `extern`: **0**
- `set_option`: only strict type-hygiene options `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` (zero `maxHeartbeats` or linter suppressions).
- Axiom dependencies: All **21/21** public `theorem`s were independently audited via `#print axioms` through `lake env lean --stdin`; every single declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Master Index of Formalized Theorems

### Section 1 — Arbitrary-Field Linear Algebra, Rank-Nullity Split, & Polymorphic `MM` Tensor Rank

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `polarized_rank_nullity_split` | [Track19.lean:L191](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L191) | Over **every** field `K`, splits any `V ≤ Mat_n(K) × Mat_n(K)` via Rank-Nullity on `π₂|_V` into `(V_A, V_B, Λ)` with `finrank V_A + finrank V_B = finrank V`, `∀ A ∈ V_A, (A, 0) ∈ V`, and `∀ B ∈ V_B, (Λ B, B) ∈ V` (zero duals/`matPerp`). |
| `[INFRA]` | `mmTensorRank_cube_le_rect` | [Track19.lean:L375](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L375) | Exact Strassen cyclic-Kronecker cube bound over **every** field `K`: `mmTensorRank K (p * k * q) ≤ (mmRectTensorRank K p k q) ^ 3`. |

---

### Section 2 — Rectangular Row-Filtration Back-Substitution & Sharp 1-D Line-Projection Telescoping

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `rect_row_filtration_backsub_finfield` | [Track19.lean:L643](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L643) | Over **every finite field `K`** (`Fintype K`), `0 < d`, `n * k + 2 * p * d ≤ finrank K W` yields `(P, T, Φ)` into `W` with `P * Φ X * T = X` via uniform averaging. |
| `[ADVANCE]` | `rect_row_filtration_backsub_infinite` | [Track19.lean:L882](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L882) | Over **every infinite field `K`** (`Infinite K`), univariate polynomial line-stepping yields `(P, T, Φ)` under `n * k + p * d ≤ finrank K W`. |
| `[ADVANCE]` | `rect_row_filtration_backsub` | [Track19.lean:L983](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L983) | Unified arbitrary-field rectangular row-filtration back-substitution (`n * k + 2 * p * d ≤ finrank K W`). |
| `[FLAGSHIP]` | `rect_row_filtration_sharp` | [Track19.lean:L1383](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L1383) | **Exact Pointwise-Sharp Rectangular Lemma Over EVERY Field `K` (Removing Strassen's Large-Field Restriction):** For **every** field `K` (finite or infinite, any char), `1 ≤ k ≤ d`, `p ≤ n`, and `W ≤ Mat_{n × d}(K)` with `n * d - finrank K W < (n - p + 1) * (d - k + 1)`, constructs `(P, T, Φ)` into `W` with `∀ X, P * Φ X * T = X` via 1-D line-projection telescoping on pivot row spaces `S_i`. |

---

### Section 3 — `[FLAGSHIP]` Exact Pointwise-Sharp Square Extraction `c = n - ⌊√h⌋` & Cascaded Bounds

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ADVANCE]` | `polarized_cascaded_extraction_to_nsq` | [Track19.lean:L1502](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L1502) | Two-stage cascaded rectangular extraction over every field `K` for any `num < den`, `8 * den ≤ (den - num) * n`, `den * h ≤ num * n²`, extracting `MM_{p, k, q}` with `p, k, q ≥ ((den - num) * n) / (8 * den)`. |
| `[ADVANCE]` | `polarized_pureA_to_nsq_any_field` | [Track19.lean:L1715](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L1715) | Single-stage pure-`A` extraction `MM_{p, k, n}` up to `h_A < n²` over every field `K`. |
| `[ADVANCE]` | `polarized_cascaded_tensor_rank_lb_any_field` | [Track19.lean:L1770](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L1770) | Arbitrary-field rectangular/cubed tensor-rank preservation up to `h < n²`. |
| `[FLAGSHIP]` | `polarized_sharp_square_extraction` | [Track19.lean:L1835](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L1835) | **Exact Pointwise-Sharp Square Polarized Extraction `c = n - ⌊√h⌋` Over EVERY Field `K`:** For **every** field `K`, every `n, h : ℕ`, and every `V ≤ Mat_n(K)²` with `(n * n + n * n) - finrank K V ≤ h`, directly extracts exact **square** polarized `MM_{c, c, c}` inside `V` for **`c = n - Nat.sqrt h`** (ZERO `ε`-loss, ZERO `n ≥ N₀` threshold!). |
| `[FLAGSHIP]` | `polarized_sharp_square_tensor_rank_lb_any_field` | [Track19.lean:L2043](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L2043) | **Direct Square Arbitrary-Field Tensor-Rank Preservation (No Cubing!):** Over **every** field `K`, any rank-`R` bilinear decomposition of `p₁.1 * p₂.2 + p₂.1 * p₁.2` on `V × V` (`codim V ≤ h`) directly forces `mmTensorRank K (n - Nat.sqrt h) ≤ R`. |

---

### Section 4 — `[WALLS]` Exact Matching `D × D` Block Obstruction (`c*(n, h, K) = n - ⌊√h⌋`) & `h = n²` Wall

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[WALL]` | `polarized_annihilation_threshold_exact_any_field` | [Track19.lean:L2152](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L2152) | **Exact `h = n²` Annihilation & `MM_{1, 1, 1}` Wall Over Every Field `K` and Every `n : ℕ`:** Every `codim V < n²` admits non-annihilation and exact `MM_{1, 1, 1}` extraction; `V₀ = {(0, B)}` has `codim V₀ = n²`, annihilates `p.1 * q.2 + q.1 * p.2`, and admits zero `MM_{1, 1, 1}` extraction. |
| `[FLAGSHIP WALL]` | `polarized_sharp_square_obstruction` | [Track19.lean:L2256](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L2256) | **Exact Matching `D × D` Block Obstruction Over EVERY Field `K`:** For every field `K`, every `D ≤ n`, and every `c > n - D`, `V_D = {(A, B) | ∀ i < D, ∀ j < D, A i j = 0}` has `codim V_D = D²` and admits **NO** polarized `MM_{c, c, c}` extraction — establishing the exact extremal formula `c*(n, h, K) = n - ⌊√h⌋` across all fields! |

---

### Section 5 — `[FLAGSHIP CIRCUIT BRIDGE]` Direct Square `𝔽₂` Circuit Bound (`f2MMTensorRank (n - ⌊√h⌋) ≤ 2m`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `deg2_product_polarForm_step` | [Track19.lean:L3026](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L3026) | Pure-`ℤ` Walsh squaring step: `IsDegLe 2` product contributes `≤ 2` to bilinear polar-form rank. |
| `[INFRA]` | `deg2_program_polarForm_span` | [Track19.lean:L3104](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L3104) | Every semantic degree-`≤ 2` `MCProgram` of `m` `AND` gates has all wire polar forms in a single `≤ 2m`-dimensional rank-`1` bilinear span. |
| `[INFRA]` | `deg2_mc_polarized_f2mmRect_tensor_rank_le` | [Track19.lean:L3177](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L3177) | Polarized rectangular degree-`≤ 2` bridge: `f2MMRectTensorRank p k q ≤ 2 * C.mcSize`. |
| `[INFRA]` | `track19_subspace_deg2_of_polarized_rect` | [Track19.lean:L3330](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L3330) | Subspace pullback + output projection bridge: any polarized `MM_{p, k, q}` extraction inside a degree-`≤ 2` subspace `V` yields `f2MMRectTensorRank p k q ≤ 2 * C.mcSize` and `f2MMTensorRank (p * k * q) ≤ (2 * C.mcSize) ^ 3`. |
| `[ADVANCE]` | `track19_subspace_deg2_to_nsq_tensor_rank_le` | [Track19.lean:L3507](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L3507) | Rectangular/cubed subspace-to-tensor-rank bridge up to `h < n²` (`p, k, q ≥ ((den - num) * n) / (8 * den)`). |
| `[MILESTONE]` | `track19_subspace_deg2_nine_tenths_tensor_rank_le` | [Track19.lean:L3541](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L3541) | Concrete `9/10` rectangular/cubed milestone (`n ≥ 80`, `p, k, q ≥ n / 80`). |
| `[FLAGSHIP]` | `track19_subspace_deg2_sharp_square_tensor_rank_le` | [Track19.lean:L3564](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L3564) | **Direct Square `𝔽₂` Circuit Tensor-Rank Bound (No Cubing, No `n ≥ N₀`!):** Unconditionally for every `n, h : ℕ`, any `f2MM n` circuit whose wires drop to `IsDegLe 2` on `V ≤ 𝔽₂^{2n²}` of codim `≤ h` satisfies **`f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize`** directly! |
| `[FLAGSHIP]` | `track19_subspace_deg2_sharp_linear_scale` | [Track19.lean:L3589](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean#L3589) | **Direct Linear-Scale Square Corollary (All `n : ℕ`, Every Fixed `num < den`):** Whenever `den * h ≤ num * n²`, unconditionally gives `((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h` AND `f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize` (no cubing, no `n ≥ N₀`!). |

---

## 2. Honest Scope, Literature Positioning, & External Assumptions

1. **Exact Quantifiers (Pointwise vs Linear-Scale):**
   - **Pointwise (`0 ≤ h ≤ n²`):** `polarized_sharp_square_extraction` and `track19_subspace_deg2_sharp_square_tensor_rank_le` hold unconditionally for **every** `n, h : ℕ` with exact square dimension `c = n - ⌊√h⌋` (giving `c = 1` at `h = n² - 1`, matched tightly by `V = span(E_{11}) × Mat_n`, and `c = 0` at `h = n²`).
   - **Linear-scale (`h ≤ (1 - ε) n²`):** `c = Ω_ε(n)` holds for every **fixed** fractional gap `ε = (den - num) / den > 0`, where `sub_sqrt_ge_half_gap` and `track19_subspace_deg2_sharp_linear_scale` prove `((den - num) * n) / (2 * den) ≤ n - Nat.sqrt h` unconditionally for all `n : ℕ`.
2. **Literature Positioning:**
   - Classical Strassen compression ([Wigderson–Zuiddam 2025, Theorem 11.12](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=111); cf. [Alman–Li, CCC 2026, §5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)) achieves `codim W < (n - p + 1)(d - k + 1)` over sufficiently large fields by duality.
   - `rect_row_filtration_sharp` removes the large-field restriction (working over every field `K`, including `𝔽₂`) via 1-D line-projection telescoping (refined during Review #1), `polarized_sharp_square_extraction` + `polarized_sharp_square_obstruction` determine `c*(n, h, K) = n - ⌊√h⌋` exactly across all fields, and `track19_subspace_deg2_sharp_square_tensor_rank_le` connects directly to Boolean `𝔽₂` circuits.
3. **External Assumptions & Cross-Track Linkage for Conditional `liminf t / n² ≥ 1/2`:**
   - Every Lean theorem in `Track19.lean` is 100% unconditional.
   - Deriving conditional `liminf t / n² ≥ 1/2` for degree-3 or affine-stepped `MM_n` circuits with `m = o(n^{9/4})` AND gates combines `track19_subspace_deg2_sharp_square_tensor_rank_le` / `track19_subspace_deg2_sharp_linear_scale` mathematically with:
     - Track 12's `stepA_deg3_program_erasure` (`h = 2 * cubicSpanDim`) and Track 12's complete affine-stepped argument at `Track12.lean:6035–6154` (**disclosure:** `Track12.lean` and `Track19.lean` define separate mathematically equivalent `MCCircuit` / `MCProgram` / `IsDegLe` / `f2MM` types so each file stays Mathlib4-only—e.g. `Track12.lean:437` states `IsDegLe` via function equality while `Track19.lean:2735` states `IsDegLe` pointwise, equivalent by function extensionality; their mathematical composition is valid, though not yet formally linked inside a single Lean module); and
     - the external pointwise lower bound `R_{𝔽₂}(MM_N) ≥ N^{9/4}` (Nov 2026 preprint; also implied for every `N ≥ 2` by `ω_{𝔽₂} = 9/4` via tensor powering `R(N^r) ≤ R(N)^r`).
   - Note that the `1/2` constant is sharp **for this codimension-only erasure strategy** (`h = 2 t` paired with `h = n²` polarized annihilation), not a tightness claim for `MM_n` circuit lower bounds themselves.

---

## 3. `#print axioms` Verification Output

Verified directly against [`RhoFloor/Frontier/Track19.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean) via `lake env lean --stdin` (exit code `0`, all **21/21** public theorems):

```text
'RhoFloor.Frontier.Track19.polarized_rank_nullity_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.mmTensorRank_cube_le_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.rect_row_filtration_backsub_finfield' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.rect_row_filtration_backsub_infinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.rect_row_filtration_backsub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.rect_row_filtration_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.polarized_cascaded_extraction_to_nsq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.polarized_pureA_to_nsq_any_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.polarized_cascaded_tensor_rank_lb_any_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.polarized_sharp_square_extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.polarized_sharp_square_tensor_rank_lb_any_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.polarized_annihilation_threshold_exact_any_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.polarized_sharp_square_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.deg2_product_polarForm_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.deg2_program_polarForm_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.deg2_mc_polarized_f2mmRect_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.track19_subspace_deg2_of_polarized_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.track19_subspace_deg2_to_nsq_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.track19_subspace_deg2_nine_tenths_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.track19_subspace_deg2_sharp_square_tensor_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track19.track19_subspace_deg2_sharp_linear_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
```
